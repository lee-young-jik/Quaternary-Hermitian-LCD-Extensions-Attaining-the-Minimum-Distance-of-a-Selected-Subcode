"""Enumerate the codimension-three subcodes of the worked [35,5,23] parent."""
from collections import Counter
from itertools import combinations, product
import json

import numpy as np

from construct import HERE, distance, gram, independent_rank, mm, projective, rank, reduce_rows, star


def reduced_bases(rows, cols):
    for pivots in combinations(range(cols), rows):
        free = [(i, j) for i, pivot in enumerate(pivots)
                for j in range(pivot + 1, cols) if j not in pivots]
        basis = np.zeros((rows, cols), dtype=np.uint8)
        basis[np.arange(rows), pivots] = 1
        for values in product(range(4), repeat=len(free)):
            for position, value in zip(free, values):
                basis[position] = value
            yield basis


def main():
    record = json.loads((HERE.parent / 'certificates/profile_paper_results_2026_11_17.json').read_text())['results'][16]
    parent, _ = reduce_rows(np.array(record['parent'], dtype=np.uint8))
    k = parent.shape[0]
    hull_test = mm(parent, star(parent))
    directions = projective(k)
    best_distance = 0
    maximizing_bases = []
    total = eligible = 0
    for basis in reduced_bases(k - 3, k):
        total += 1
        if rank(mm(basis, hull_test)) < k - 3:
            continue
        eligible += 1
        words = mm(basis, parent)
        d0 = int(np.count_nonzero(mm(projective(k - 3), words), axis=1).min())
        if d0 > best_distance:
            best_distance = d0
            maximizing_bases.clear()
        if d0 == best_distance:
            maximizing_bases.append(basis.copy())

    weights = np.count_nonzero(mm(directions, parent), axis=1)
    quotient_columns = projective(3).T
    totals = []
    for basis in maximizing_bases:
        annihilator = directions[~mm(directions, basis.T).any(axis=1)]
        V = reduce_rows(annihilator)[0][:3].T
        images = mm(directions, V)
        active = images.any(axis=1)
        # Proportional nonzero images have identical column incidence patterns.
        patterns, classes = np.unique(mm(images[active], quotient_columns) != 0,
                                      axis=0, return_inverse=True)
        assert len(patterns) == 21 and np.all(patterns.sum(axis=0) == 16)
        deficits = np.zeros(len(patterns), dtype=int)
        np.maximum.at(deficits, classes, best_distance - weights[active])
        totals.append(int(deficits.sum()))

    lower = max(3, best_distance - int(weights.min()), (min(totals) + 15) // 16)
    assert (total, eligible, len(maximizing_bases), best_distance) == (5797, 5712, 21, 27)
    assert min(totals) == 73 and lower == 5

    # Verify the displayed block in the manuscript's original parent basis.
    original = np.array(record['parent'], dtype=np.uint8)
    V = np.array(record['space'], dtype=np.uint8)
    F = np.array([[0, 0, 0, 1, 1], [1, 1, 1, 0, 0], [1, 2, 3, 0, 1]], dtype=np.uint8)
    attachment = mm(V, F)
    protected = ~mm(directions, V).any(axis=1)
    assert rank(attachment) == 3 and F.shape[1] == lower
    assert np.count_nonzero(mm(directions[protected], original), axis=1).min() == best_distance
    protected_basis = np.array([[1, 0, 2, 3, 2], [0, 1, 3, 3, 3]], dtype=np.uint8)
    assert rank(protected_basis) == 2 and not mm(protected_basis, V).any()
    coefficients = np.array(list(product(range(4), repeat=2))[1:], dtype=np.uint8)
    protected_words = mm(mm(coefficients, protected_basis), original)
    protected_weights = Counter(np.count_nonzero(protected_words, axis=1).tolist())
    assert protected_weights == {27: 12, 28: 3}
    extended = np.column_stack((original, attachment)).tolist()
    assert distance(extended) == best_distance and independent_rank(gram(extended)) == k
    print(dict(parent=record['parent_parameters'], examined=total, transverse=eligible,
               maximizers=len(maximizing_bases), minimum_deficit=min(totals),
               minimum_columns=lower, protected_weights=dict(protected_weights),
               output=[len(extended[0]), k, best_distance]))


if __name__ == '__main__':
    main()
