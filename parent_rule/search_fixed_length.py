"""Search a supplied GF(4) parent for a rank-three extension at a fixed length."""

import argparse
import json
from pathlib import Path

import numpy as np

from attain_maximum import digits, kernel_basis, subspaces
from construct import HERE, distance, gram, independent_rank, mm, rank, star
from search_directional_extension import shortest_extension


def search(parent, length, lower):
    """Return a witness attaining the largest feasible protected distance."""
    k, n = parent.shape
    if not 4 <= k <= 6 or rank(parent) != k:
        raise ValueError("expected a full-row-rank parent with dimension 4 to 6")
    budget = length - n
    if budget < 3:
        return {"status": "infeasible", "reason": "fewer than three new coordinates"}

    messages = digits(np.arange(4**k), k)
    weights = np.count_nonzero(mm(messages, parent), axis=1)
    parent_distance = int(weights[1:].min())
    gamma = mm(parent, star(parent))
    if k - rank(gamma) > 3:
        return {"status": "infeasible", "reason": "parent hull dimension exceeds three"}

    floor = max(lower, parent_distance)
    if parent_distance + budget <= floor:
        return {"status": "infeasible", "reason": "a lightest parent word cannot gain enough weight",
                "distance_ceiling": parent_distance + budget}
    weights[~mm(messages, gamma).any(axis=1)] = 0
    bases, points = subspaces(k)
    protected_distances = weights[points].min(axis=1)
    best_protected = int(protected_distances.max())
    upper = min(best_protected, parent_distance + budget)
    if upper <= floor:
        return {"status": "infeasible", "reason": "distance ceiling does not exceed the target floor",
                "maximum_eligible_distance": best_protected or None, "distance_ceiling": upper}
    tried = 0
    for target in range(upper, floor, -1):
        for i in np.flatnonzero(protected_distances == target):
            basis = bases[i]
            quotient = kernel_basis(basis.T, messages).T
            tried += 1
            candidate = shortest_extension(parent, quotient, target - 1, budget)
            if candidate is None:
                continue

            suffix = np.asarray(candidate["attachment"], dtype=np.uint8)
            suffix = np.pad(suffix, ((0, 0), (0, budget - suffix.shape[1])))
            generator = np.column_stack((parent, suffix)).tolist()
            assert rank(suffix) == 3 and not mm(basis, suffix).any()
            assert distance(mm(basis, parent).tolist()) == target
            assert distance(generator) == target and independent_rank(gram(generator)) == k
            return {
                "status": "found",
                "parent": [n, k, parent_distance],
                "comparison_lower": lower,
                "output": [length, k, target],
                "protected_basis_messages": basis.tolist(),
                "nonzero_columns_appended": candidate["columns"],
                "generator": generator,
                "subspaces_tried": tried,
            }
    return {"status": "infeasible", "subspaces_tried": tried,
            "maximum_eligible_distance": best_protected}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--parent", type=Path, help="JSON matrix with entries 0, 1, 2, 3")
    inputs.add_argument("--table1-row", type=int, help="Reuse the parent from a published result")
    parser.add_argument("--length", type=int, required=True, help="Target output length")
    parser.add_argument("--lower", type=int, required=True, help="Comparison distance to exceed")
    args = parser.parse_args()

    if args.parent is not None:
        values = json.loads(args.parent.read_text())
    else:
        rows = (HERE.parent / "codes/table1.jsonl").read_text().splitlines()
        if not 1 <= args.table1_row <= len(rows):
            parser.error("Table 1 row number is out of range")
        row = json.loads(rows[args.table1_row - 1])
        values = [list(map(int, word[:row["parent"][0]])) for word in row["generator"]]
    parent = np.asarray(values)
    if parent.ndim != 2 or parent.dtype.kind not in "iu" or np.any((parent < 0) | (parent > 3)):
        parser.error("parent must be a rectangular matrix with entries 0, 1, 2, 3")
    try:
        result = search(parent.astype(np.uint8), args.length, args.lower)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(result))


if __name__ == "__main__":
    main()
