"""Run the protected-subcode construction on the available parent grid."""

import argparse
from collections import Counter
import json
from pathlib import Path

import numpy as np

from attain_maximum import build, digits, subspaces
from audit_parent_grid import audit
from construct import HERE, mm, star


def run(grid):
    catalog = {}
    for cell in grid:
        for record in cell["candidates"]:
            if record["hull_dimension"] > 3:
                record["result"] = "hull_too_large"
                continue
            n, k = cell["n"], cell["k"]
            if k > 6:
                record["result"] = "exact_subcode_enumeration_pending"
                continue

            name = record["file"]
            if name not in catalog:
                catalog[name] = (HERE.parent / name).read_text().splitlines()
            row = json.loads(catalog[name][record["line"] - 1])
            parent = np.array([list(map(int, word[:n])) for word in row["generator"]],
                              dtype=np.uint8)
            messages = digits(np.arange(4**k), k)
            weights = np.count_nonzero(mm(messages, parent), axis=1)
            distance = int(weights[1:].min())
            assert distance == record["recorded_parent_distance"]
            weights[~mm(messages, mm(parent, star(parent))).any(axis=1)] = 0
            _, points = subspaces(k)
            target = int(weights[points].min(axis=1).max())
            record["maximum_eligible_distance"] = target or None
            if target <= distance:
                record["result"] = "no_eligible_distance_gain"
                continue

            suffix = np.array([list(map(int, word[n:])) for word in row["generator"]],
                              dtype=np.uint8)
            construction = build(parent, suffix, record["line"])
            assert construction["target"] == target
            record["result"] = "verified_extension"
            record["output"] = construction["output"]
            record["protected_basis_messages"] = construction["basis_messages"]
            record["appended_block"] = construction["added"]
        yield cell


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    counts = Counter()
    with args.output.open("w") as output:
        for row in run(audit()):
            counts.update(record["result"] for record in row["candidates"])
            output.write(json.dumps(row) + "\n")
    print(json.dumps(dict(sorted(counts.items()))))


if __name__ == "__main__":
    main()
