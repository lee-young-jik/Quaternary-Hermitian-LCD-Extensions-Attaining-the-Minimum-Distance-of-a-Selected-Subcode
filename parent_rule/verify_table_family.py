"""Check the Table 1 catalog by enumerating one message per nonzero scalar orbit."""
from collections import defaultdict
from functools import lru_cache
import json

import numpy as np

from construct import HERE, mm, projective, rank, star


@lru_cache(maxsize=None)
def messages(k):
    return projective(k)


def inspect_generator(strings, expected):
    n, k, d = expected
    g = np.asarray([list(map(int, row)) for row in strings], dtype=np.uint8)
    assert g.shape == (k, n) and np.all(g < 4)
    p, a = g[:, :-3], g[:, -3:]
    assert rank(a) == 3 and rank(mm(g, star(g))) == k
    words = mm(messages(k), g)
    old = np.count_nonzero(words[:, :-3], axis=1)
    gain = np.count_nonzero(words[:, -3:], axis=1)
    assert 0 < old.min() < d and old[gain == 0].min() == d
    weights = old + gain
    assert weights.min() == d
    counts = 3 * np.bincount(weights, minlength=n+1)
    counts[0] = 1
    assert counts.sum() == 4**k
    return [n-3, k, int(old.min())], counts.tolist()


def main():
    representatives = json.loads((HERE / "published_interval_witnesses.json").read_text())["records"]
    signatures = defaultdict(set)
    for line in (HERE.parent / "codes/table1_families.jsonl").read_text().splitlines():
        record = json.loads(line)
        i = record["table1_row"]
        ref = representatives[i-1]
        assert ref["table1_row"] == i and ref["output"] == record["output"]
        d = record["output"][2]
        lo, hi = ref["literature_bounds"]
        assert lo < d <= hi
        parent, counts = inspect_generator(record["generator"], record["output"])
        assert parent == record["parent"] and counts == record["weight_distribution"]
        assert tuple(counts) not in signatures[i]
        signatures[i].add(tuple(counts))
    for ref in representatives:
        _, counts = inspect_generator(ref["generator"], ref["output"])
        assert tuple(counts) in signatures[ref["table1_row"]]
    print({i:len(s) for i,s in sorted(signatures.items())})


if __name__ == "__main__":
    main()
