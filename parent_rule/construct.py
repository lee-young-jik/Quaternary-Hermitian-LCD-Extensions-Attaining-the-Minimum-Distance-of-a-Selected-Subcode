"""Apply the fixed-coordinate prefix rule to every parent in the original 68 records."""
import json
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "certificates"))
sys.path.insert(0, str(HERE.parent / "n60_search"))
from continue_seed_records_2026_11_16 import projective
from verify_repetition_parent_rule_2026_11_16 import M, mm, star, rank
from verify_quantum import distance, gram, rank as independent_rank


def reduce_rows(matrix):
    a = matrix.copy()
    pivots = []
    for j in range(a.shape[1]):
        i = len(pivots)
        nz = np.flatnonzero(a[i:, j])
        if not len(nz):
            continue
        a[[i, i+nz[0]]] = a[[i+nz[0], i]]
        x = a[i, j]
        a[i] = M[M[x, x], a[i]]
        coeff = a[:, j].copy()
        coeff[i] = 0
        a ^= M[coeff[:, None], a[i]]
        pivots.append(j)
    return a, pivots


def construct(p):
    k, n = p.shape
    H = mm(p, star(p))
    u = projective(k)
    weights = np.count_nonzero(mm(u, p), axis=1)
    d = int(min(weights))
    light = u[weights <= d+1]
    radical = u[~np.any(mm(u, H), axis=1)]
    h = k-rank(H)
    for r in range(1, k+1):
        _, pivots = reduce_rows(radical[:, :r])
        if len(pivots) == h and np.all(np.any(light[:, :r], axis=1)):
            break
    I = np.eye(k, dtype=np.uint8)
    e = np.column_stack((p, I[:, pivots], I[:, :r], I[:, :r])).tolist()
    actual = distance(e)
    assert distance(p.tolist()) == d and independent_rank(gram(e)) == k
    assert actual >= d+2 and len(e[0]) == n+h+2*r
    return dict(parent=[n,k,d], h=h,r=r,s=h+2*r,pivots=[i+1 for i in pivots],
                output=[len(e[0]),k,actual], generator=e)


def main():
    records = json.loads((HERE.parent/'certificates/profile_paper_results_2026_11_17.json').read_text())['results']
    bank = {}
    for i, row in enumerate(records, 1):
        p, piv = reduce_rows(np.array(row['parent'], dtype=np.uint8))
        assert len(piv) == len(p)
        key = tuple(map(tuple,p.tolist()))
        if key not in bank:
            bank[key] = construct(p)
            bank[key]['source_rows'] = []
        result = bank[key]
        assert result['parent'] == row['parent_parameters']
        result['source_rows'].append(i)
    out = sorted(bank.values(),key=lambda x:(x['parent'],x['source_rows'][0]))
    (HERE/'certificates.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    from collections import Counter
    print(len(out),Counter(x['output'][2]-x['parent'][2] for x in out))
    for x in out:
        print(x['parent'],x['h'],x['r'],x['output'])

if __name__=='__main__':
    main()
