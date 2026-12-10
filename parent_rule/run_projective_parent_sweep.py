"""Try one reproducibly constructed parent at each length for each chosen dimension."""

import argparse
import json
from pathlib import Path

import numpy as np

from attain_maximum import build, digits, subspaces
from construct import mm, projective, rank, star


def sweep(k, max_length):
    # Begin with a basis so that every prefix has full row rank. Each new
    # column favors currently light words. Break score ties by column order.
    representatives = projective(k)
    basis = np.eye(k, dtype=np.uint8)
    columns = basis.copy()
    hits = mm(representatives, representatives.T) != 0
    available = ~np.any(np.all(representatives[:, None, :] == basis[None, :, :], axis=2), axis=1)
    projective_weights = np.count_nonzero(mm(representatives, basis), axis=1)
    _, points = subspaces(k)
    messages = digits(np.arange(4**k), k)
    for n in range(k, max_length + 1):
        if n > k:
            if not available.any():
                available[:] = True
            candidates = np.flatnonzero(available)
            for weight in np.unique(projective_weights):
                if len(candidates) == 1:
                    break
                light_words = np.flatnonzero(projective_weights == weight)
                scores = hits[np.ix_(light_words, candidates)].sum(axis=0)
                candidates = candidates[scores == scores.max()]
            j = int(candidates[0])
            available[j] = False
            projective_weights += hits[:, j]
            columns = np.column_stack((columns, representatives[j]))

        gram = mm(columns, star(columns))
        weights = np.count_nonzero(mm(messages, columns), axis=1)
        d = int(weights[1:].min())
        hull = k - rank(gram)
        record = {"parent": [n, k, d], "hull_dimension": hull,
                  "parent_generator": [''.join(map(str, row)) for row in columns]}
        if hull > 3:
            record["status"] = "hull_too_large"
        else:
            weights[~mm(messages, gram).any(axis=1)] = 0
            target = int(weights[points].min(axis=1).max())
            record["maximum_eligible_distance"] = target or None
            if target <= d:
                record["status"] = "no_eligible_distance_gain"
            else:
                witness = build(columns, np.empty((k, 0), dtype=np.uint8), n)
                assert witness["target"] == target
                record.update(status="verified_extension", output=witness["output"],
                              protected_basis_messages=witness["basis_messages"],
                              appended_block=witness["added"])
        yield record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--dimension", action="append", type=int, choices=range(4, 7))
    parser.add_argument("--max-length", type=int, default=100)
    args = parser.parse_args()
    with args.output.open("w") as stream:
        for k in sorted(set(args.dimension or [5, 6])):
            if args.max_length < k:
                parser.error("max length must be at least the parent dimension")
            for record in sweep(k, args.max_length):
                stream.write(json.dumps(record) + "\n")


if __name__ == "__main__":
    main()
