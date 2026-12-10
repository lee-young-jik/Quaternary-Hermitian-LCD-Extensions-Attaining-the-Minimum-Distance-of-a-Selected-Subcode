"""Test one deterministic GF(4) parent at every pair 4 <= k <= n <= 100.

For dimensions above six, certify results using messages of support at most
two. A positive witness is exact when that support range also contains its
upper-bound witness for the protected distance.
"""

import argparse
import gzip
import io
import json
from collections import Counter
from pathlib import Path

import numpy as np

from construct import M, mm, projective, reduce_rows, star
from run_projective_parent_sweep import sweep


def pivots(matrix):
    return reduce_rows(matrix)[1]


def left_kernel(matrix):
    reduced, columns = reduce_rows(matrix.T)
    free = [j for j in range(matrix.shape[0]) if j not in columns]
    basis = np.eye(matrix.shape[0], dtype=np.uint8)[free]
    basis[:, columns] = reduced[:len(columns), free].T
    return basis


def parity_block(k, extra):
    # Quartic classes modulo 101 give a fixed circulant array of symbols.
    classes = np.zeros(101, dtype=np.uint8)
    residues = [1, 10, 100, 91]
    for i in range(1, 101):
        classes[i] = residues.index(pow(i, 25, 101))
    return classes[(np.arange(k)[:, None] - np.arange(1, extra + 1)) % 101]


def large_dimension(k, max_length):
    basis = np.eye(k, dtype=np.uint8)
    parity = parity_block(k, max_length - k)
    rows = np.arange(k)
    first, second = np.triu_indices(k, 1)
    first, second = first.repeat(3), second.repeat(3)
    coefficient = np.tile([1, 2, 3], len(first) // 3)
    one_weights = np.ones(k, dtype=np.uint8)
    two_weights = np.full(len(first), 2, dtype=np.uint8)
    gamma = basis.copy()
    directions = projective(3)
    quotients = [directions[(a * rows + b) % len(directions)]
                 for a, b in [(1, 0), (2, 1), (3, 2), (7, 4)]]

    for n in range(k, max_length + 1):
        s = n - k
        if s:
            col = parity[:, s - 1]
            one_weights += col != 0
            two_weights += (col[first] ^ M[col[second], coefficient]) != 0
            gamma ^= mm(col[:, None], star(col[:, None]))
        hull = left_kernel(gamma)
        record = {"parent_pair": [n, k], "hull_dimension": len(hull),
                  "parent_generator": [''.join(map(str, row)) for row in
                                       np.column_stack((basis, parity[:, :s]))]}
        d = int(min(one_weights.min(), two_weights.min()))
        record["parent_distance_lower"] = min(d, 3)
        record["parent_distance_upper"] = d
        if d <= 3:
            record["parent_distance"] = d
        if len(hull) > 3:
            record["status"] = "hull_too_large"
            yield record
            continue
        if d >= 3:
            record["status"] = "higher_weight_layers_pending"
            yield record
            continue

        light_one = one_weights == d
        light_two = two_weights == d
        record["status"] = "no_certificate_in_bounded_quotient_search"
        for V in quotients:
            if len(pivots(V)) != 3:
                continue
            repair = pivots(mm(hull, V))
            if len(repair) != len(hull):
                continue
            if np.any(~V[light_one].any(axis=1)):
                continue
            pair_image = V[first] ^ M[V[second], coefficient[:, None]]
            if np.any(~pair_image[light_two].any(axis=1)):
                continue
            target = d + 1
            # An explicit word at target weight supplies the upper bound
            # on d(B). All words below target were tested above.
            single_witness = np.flatnonzero((one_weights == target) & ~V.any(axis=1))
            pair_witness = np.flatnonzero((two_weights == target) & ~pair_image.any(axis=1))
            witness = np.zeros(k, dtype=np.uint8)
            if len(single_witness):
                witness[single_witness[0]] = 1
            elif len(pair_witness):
                i = pair_witness[0]
                witness[first[i]], witness[second[i]] = 1, coefficient[i]
            else:
                continue
            suffix = np.column_stack((V[:, repair], V, V))
            assert len(pivots(suffix)) == 3
            assert not mm(witness[None, :], suffix).any()
            assert np.count_nonzero(witness) + np.count_nonzero(
                mm(witness[None, :], parity[:, :s])) == target
            assert len(pivots(gamma ^ mm(suffix, star(suffix)))) == k
            record.update(status="verified_extension", protected_distance=target,
                          output=[n + suffix.shape[1], k, target],
                          protected_minimum_witness=witness.tolist(),
                          appended_block=suffix.tolist())
            break
        yield record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--max-length", type=int, default=100, choices=range(7, 101), metavar="7..100")
    args = parser.parse_args()
    counts = Counter()
    with args.output.open("wb") as raw, gzip.GzipFile(fileobj=raw, mode="wb", mtime=0) as zipped:
        with io.TextIOWrapper(zipped, encoding="utf-8") as stream:
            for k in range(4, args.max_length + 1):
                candidates = sweep(k, args.max_length) if k <= 6 else large_dimension(k, args.max_length)
                for record in candidates:
                    counts[record["status"]] += 1
                    stream.write(json.dumps(record, separators=(",", ":")) + "\n")
    print(json.dumps(dict(sorted(counts.items()))))


if __name__ == "__main__":
    main()
