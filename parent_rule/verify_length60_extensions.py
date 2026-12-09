"""Enumerate the projective messages of the rank-three extensions in the length-60 search."""
import json

from construct import HERE
from verify_table_family import inspect_generator


def main():
    seen = set()
    with (HERE.parent / "codes/length60_extensions.jsonl").open() as records:
        for line in records:
            case = json.loads(line)
            n, k, d = case["output"]
            assert (n, k) not in seen and n <= 60
            seen.add((n, k))
            parent, _ = inspect_generator(case["generator"], [n, k, d])
            assert parent == case["parent"]
            if case["reported_in_comparison_table"]:
                assert case["published_distance"] <= case["checked_lower"] < d <= case["upper"]
    print(f"Verified {len(seen)} parent, protected and extended minimum distances and Hermitian Gram ranks.")


if __name__ == "__main__":
    main()
