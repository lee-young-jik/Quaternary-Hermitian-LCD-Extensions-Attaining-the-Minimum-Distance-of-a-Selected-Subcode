"""Find a shortest LCD extension in a given space that exceeds a comparison lower bound."""
import itertools
import json
import numpy as np

from construct import HERE, distance, independent_rank, gram, mm, projective, rank, star


def shortest_extension(P, V, lower, max_columns):
    """Return the first shortest normalized multiset; use lower for the fixed distance threshold."""
    k, n = P.shape
    r = V.shape[1]
    assert rank(P) == k and rank(V) == r and V.shape[0] == k
    messages = projective(k)
    weights = np.count_nonzero(mm(messages,P),axis=1)
    images = mm(messages,V)
    protected = ~images.any(axis=1)
    if np.any(weights[protected] <= lower):
        return None
    columns = projective(r).T
    hits = (mm(images,columns) != 0).astype(np.int32)
    # Messages in a projective fiber have identical hit patterns. Only its maximum deficit matters.
    patterns, classes = np.unique(hits[~protected],axis=0,return_inverse=True)
    deficits = np.zeros(len(patterns),dtype=np.int32)
    np.maximum.at(deficits,classes,lower+1-weights[~protected].astype(np.int32))
    start = max(r,lower+1-int(weights.min()),(int(deficits.sum())+4**(r-1)-1)//4**(r-1))
    H = mm(P,star(P))
    for s in range(start,max_columns+1):
        for indices in itertools.combinations_with_replacement(range(columns.shape[1]),s):
            if np.any(patterns[:,indices].sum(axis=1) < deficits):
                continue
            F = columns[:,indices]
            if rank(F) != r:
                continue
            A = mm(V,F)
            if rank(H ^ mm(A,star(A))) != k:
                continue
            E = np.column_stack((P,A)).tolist()
            D = distance(E)
            assert D>lower and independent_rank(gram(E))==k
            return dict(parent=[n,k,int(weights.min())],lower=lower,columns=s,indices=list(indices),
                        output=[n+s,k,D],attachment=A.tolist(),deficit_sum=int(deficits.sum()))
    return None


if __name__ == '__main__':
    record=json.loads((HERE.parent/'certificates/profile_paper_results_2026_11_17.json').read_text())['results'][16]
    P=np.array(record['parent'],dtype=np.uint8)
    V=np.array(record['space'],dtype=np.uint8)
    d0=min(np.count_nonzero(mm(projective(len(P)),P),axis=1)[~mm(projective(len(P)),V).any(axis=1)])
    found=shortest_extension(P,V,int(d0)-1,5)
    assert found and found['output']==[40,5,27] and found['deficit_sum']==73
    print(json.dumps(found))
