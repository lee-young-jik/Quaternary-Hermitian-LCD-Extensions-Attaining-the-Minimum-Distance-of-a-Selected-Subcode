"""Construct and verify a rank-three extension attaining the best eligible subcode distance."""
import json
from functools import lru_cache
from itertools import combinations

import numpy as np

from construct import HERE, M, distance, gram, independent_rank, mm, projective, rank, reduce_rows, star
from verify_directional_archive import archived_blocks


def digits(ids, width):
    return ((np.asarray(ids)[..., None] >> (2 * np.arange(width))) & 3).astype(np.uint8)


def encode(words):
    return (words @ (4 ** np.arange(words.shape[-1]))).astype(np.uint16)


@lru_cache(maxsize=3)
def subspaces(k):
    """All RREF message bases, with one encoded word per projective point of each span."""
    dim = k - 3
    coeff = projective(dim)
    bases, indices = [], []
    for pivots in combinations(range(k), dim):
        free = [(i, j) for i, pivot in enumerate(pivots)
                for j in range(pivot + 1, k) if j not in pivots]
        count = 4 ** len(free)
        block = np.zeros((count, dim, k), dtype=np.uint8)
        block[:, np.arange(dim), pivots] = 1
        if free:
            rr, cc = zip(*free)
            block[:, rr, cc] = digits(np.arange(count), len(free))
        points = np.zeros((count, len(coeff)), dtype=np.uint16)
        for i in range(dim):
            multiples = encode(M[np.arange(4)[None, :, None], block[:, i, None, :]])
            points ^= multiples[:, coeff[:, i]]
        bases.append(block)
        indices.append(points)
    all_bases = np.concatenate(bases)
    expected = np.prod([4**k - 4**i for i in range(dim)], dtype=object) // np.prod(
        [4**dim - 4**i for i in range(dim)], dtype=object)
    assert len(all_bases) == expected
    return all_bases, np.concatenate(indices)


def kernel_basis(matrix, messages):
    kernel = messages[~mm(messages, matrix).any(axis=1)]
    if not len(kernel):
        return np.zeros((0, matrix.shape[0]), dtype=np.uint8)
    reduced, pivots = reduce_rows(kernel)
    return reduced[:len(pivots)]


def build(parent, archived, index):
    k, n = parent.shape
    messages = digits(np.arange(4**k), k)
    weights = np.count_nonzero(mm(messages, parent), axis=1)
    d = int(min(weights[1:]))
    gamma = mm(parent, star(parent))
    hull = ~mm(messages, gamma).any(axis=1)
    scores = weights.copy()
    scores[hull] = 0
    bases, points = subspaces(k)
    minima = scores[points].min(axis=1)
    target = int(minima.max())
    assert target > d
    basis = bases[int(minima.argmax())]
    previous_kernel = kernel_basis(archived, messages)
    reuse = False
    if rank(archived) == 3:
        protected = ~mm(messages[1:], archived).any(axis=1)
        reuse = int(scores[1:][protected].min()) == target and distance(np.column_stack((parent, archived)).tolist()) == target
    if reuse:
        basis = previous_kernel
        added = archived
    else:
        v = kernel_basis(basis.T, messages).T
        # Choose independent restrictions to the hull. These columns repair the Gram matrix.
        hull_basis = kernel_basis(gamma, messages)
        _, pivot = reduce_rows(mm(hull_basis, v))
        added = v[:, pivot]
        directions = mm(v, projective(3).T)
        gains = mm(messages[1:], directions) != 0
        remaining = np.maximum(0, target - weights[1:] - np.count_nonzero(mm(messages[1:], added), axis=1))
        while remaining.any() or rank(added) < 3:
            if remaining.any():
                j = int(np.argmax(np.minimum(remaining, 2) @ gains))
            else:
                j = next(i for i in range(directions.shape[1])
                         if rank(np.column_stack((added, directions[:, i]))) > rank(added))
            col = directions[:, j:j+1]
            added = np.column_stack((added, col, col))
            remaining = np.maximum(0, remaining - 2*gains[:, j])
    ext = np.column_stack((parent, added)).tolist()
    assert rank(added) == 3 and rank(basis) == k-3 and not mm(basis, added).any()
    assert rank(mm(basis,gamma)) == k-3 and distance(mm(basis, parent).tolist()) == target
    assert distance(ext) == target and independent_rank(gram(ext)) == k
    return dict(row=index, parent=[n,k,d], subspaces=len(bases), maximizers=int((minima==target).sum()),
                basis_messages=basis.tolist(), target=target, added=added.tolist(), original_block_reused=reuse,
                output=[len(ext[0]),k,target])


def main():
    records = json.loads((HERE/'directional_table_records.json').read_text())
    archive = {(family, i):(parent, added) for family,i,parent,added,_ in archived_blocks()}
    results = []
    for i,r in enumerate(records,1):
        parent, added = archive[r['source'],r['record']]
        result = build(np.array(parent,np.uint8),np.array(added,np.uint8),i)
        result.update(source=r['source'], record=r['record'])
        results.append(result)
    (HERE/'maximum_distance_extensions.json').write_text(json.dumps(results,separators=(',',':'))+'\n')
    print('Verified',len(results),'extensions')


if __name__ == '__main__':
    main()
