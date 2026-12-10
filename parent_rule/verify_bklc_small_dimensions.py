"""Compute the exact maximum eligible protected distance for frozen BKLC parents."""

import argparse
from collections import Counter
import json
from pathlib import Path

import numpy as np

from attain_maximum import build, digits, subspaces
from construct import mm, rank, star


def check(record):
    if record["status"] != "parent":
        return record
    n, k = record["n"], record["k"]
    parent = np.array([list(map(int, row)) for row in record["generator"]], dtype=np.uint8)
    gram = mm(parent, star(parent))
    assert rank(parent) == k and k - rank(gram) == record["hull_dimension"]
    if record["hull_dimension"] > 3:
        return {"n": n, "k": k, "status": "hull_too_large"}
    messages = digits(np.arange(4**k), k)
    weights = np.count_nonzero(mm(messages, parent), axis=1)
    distance = int(weights[1:].min())
    weights[~mm(messages, gram).any(axis=1)] = 0
    _, points = subspaces(k)
    best = int(weights[points].min(axis=1).max())
    result = {"n": n, "k": k, "parent_distance": distance,
              "maximum_eligible_distance": best or None}
    if best <= distance:
        return dict(result, status="no_eligible_distance_gain")
    witness = build(parent, np.empty((k, 0), dtype=np.uint8), n)
    assert witness["target"] == best
    return dict(result, status="verified_maximum_extension", output=witness["output"],
                protected_basis_messages=witness["basis_messages"], suffix=witness["added"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parents", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    counts = Counter()
    with args.output.open("w") as output:
        for n in range(4, 101):
            path = args.parents / f"parents-{n:03}.jsonl"
            for record in map(json.loads, path.read_text().splitlines()):
                if record["k"] > 6:
                    break
                result = check(record)
                counts[result["status"]] += 1
                output.write(json.dumps(result) + "\n")
    print(json.dumps(dict(sorted(counts.items()))))


if __name__ == "__main__":
    main()
