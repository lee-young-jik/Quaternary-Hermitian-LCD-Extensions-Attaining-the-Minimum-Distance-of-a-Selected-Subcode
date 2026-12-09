"""Enumerate the projective messages of the rank-three extensions in the length-60 search."""
import argparse
import json

from construct import HERE
from verify_table_family import inspect_generator


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--beyond-60", action="store_true")
    args = parser.parse_args()
    name = "length-over-60-extensions.jsonl" if args.beyond_60 else "length60_extensions.jsonl"
    seen = set()
    with (HERE.parent / "codes" / name).open() as records:
        for line in records:
            case = json.loads(line)
            n, k, d = case["output"]
            assert (n, k) not in seen and ((n > 60) == args.beyond_60)
            seen.add((n, k))
            parent, _ = inspect_generator(case["generator"], [n, k, d])
            assert parent == case["parent"]
            if args.beyond_60:
                assert case["search_lower"] < d <= case["upper"]
            elif case["reported_in_comparison_table"]:
                assert case["published_distance"] <= case["checked_lower"] < d <= case["upper"]
    print(f"Verified {len(seen)} parent, protected and extended minimum distances and Hermitian Gram ranks.")


if __name__ == "__main__":
    main()
