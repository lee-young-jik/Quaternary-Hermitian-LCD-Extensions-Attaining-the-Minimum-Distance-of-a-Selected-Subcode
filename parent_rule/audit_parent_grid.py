"""List every parent length and dimension through 100 and link archived candidates."""

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path

import numpy as np

from construct import HERE, mm, rank, star


GENERATOR_CATALOGS = (
    "table1.jsonl",
    "table2.jsonl",
    "all_extensions.jsonl",
    "supporting_archive.jsonl",
    "length60_extensions.jsonl",
    "length-over-60-extensions.jsonl",
)


def audit():
    parents = defaultdict(dict)
    for name in GENERATOR_CATALOGS:
        for line, raw in enumerate((HERE.parent / "codes" / name).read_text().splitlines(), 1):
            row = json.loads(raw)
            n, k, distance = row["parent"]
            if not 4 <= k <= n <= 100:
                continue
            key = tuple(word[:n] for word in row["generator"])
            if key in parents[n, k]:
                continue
            matrix = np.array([list(map(int, word)) for word in key], dtype=np.uint8)
            assert matrix.shape == (k, n) and rank(matrix) == k
            hull = k - rank(mm(matrix, star(matrix)))
            parents[n, k][key] = {
                "file": f"codes/{name}",
                "line": line,
                "recorded_parent_distance": distance,
                "hull_dimension": hull,
            }

    for n in range(1, 101):
        for k in range(1, n + 1):
            candidates = list(parents.get((n, k), {}).values())
            if k < 4:
                status = "outside_rank_three_protection"
            elif not candidates:
                status = "parent_matrix_needed"
            elif all(record["hull_dimension"] > 3 for record in candidates):
                status = "archived_matrices_fail_hull_test"
            else:
                status = "archived_matrix_passes_hull_test"
            yield {"n": n, "k": k, "status": status, "candidates": candidates}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="Destination JSON Lines file")
    args = parser.parse_args()
    records = list(audit())
    args.output.write_text("".join(json.dumps(row) + "\n" for row in records))
    print(json.dumps(Counter(row["status"] for row in records), sort_keys=True))


if __name__ == "__main__":
    main()
