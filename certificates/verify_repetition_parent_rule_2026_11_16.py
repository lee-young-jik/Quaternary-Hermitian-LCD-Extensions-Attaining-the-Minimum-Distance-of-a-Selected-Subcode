"""Separate polynomial-field implementation; no constructor import."""
import json
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parent

def mul(a,b):
    z=0
    for _ in range(2):
        if b&1:z^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return z

M=np.array([[mul(a,b) for b in range(4)] for a in range(4)],dtype=np.uint8)
def mm(A,B):
    C=np.zeros((len(A),B.shape[1]),dtype=np.uint8)
    for j in range(A.shape[1]):C^=M[A[:,j,None],B[None,j,:]]
    return C
def star(A):return M[A,A].T
def rank(A):
    B=A.copy();r=0
    for j in range(B.shape[1]):
        ids=np.flatnonzero(B[r:,j])
        if not len(ids):continue
        q=r+ids[0];B[[r,q]]=B[[q,r]];v=int(B[r,j]);B[r]=M[mul(v,v),B[r]]
        for i in range(len(B)):
            if i!=r:B[i]^=M[B[i,j],B[r]]
        r+=1
        if r==len(B):break
    return r

if __name__=='__main__':
    data=json.loads((ROOT/'repetition_parent_minimum_removal_2026_11_16.json').read_text())
    results=[]
    for q in data['examples']:
        k,r=q['k'],q['repetitions'];G=np.array(q['parent_generator'],dtype=np.uint8)
        E=np.array(q['output_generator'],dtype=np.uint8);A=np.array(q['added_columns'],dtype=np.uint8)
        J=[j-1 for j in q['removed_1based']]
        assert J==[0,r,2*r,2*r+1]
        assert np.array_equal(G,np.repeat(np.eye(k,dtype=np.uint8),r,axis=1))
        assert np.array_equal(E,np.column_stack([np.delete(G,J,axis=1),A]))
        H=mm(E,star(E));T=np.eye(k,dtype=np.uint8);T[3:,0]=1
        block=mm(mm(T,H),star(T));K=np.array([[0,3,3],[2,0,2],[2,3,0]],dtype=np.uint8)
        expected=np.eye(k,dtype=np.uint8);expected[:3,:3]=K
        assert np.array_equal(block,expected) and rank(H)==k
        histogram=np.zeros(E.shape[1]+1,dtype=np.int64)
        for first in range(1,4**k,8192):
            values=np.arange(first,min(first+8192,4**k),dtype=np.uint64)
            U=np.column_stack([((values//4**i)%4).astype(np.uint8) for i in range(k-1,-1,-1)])
            weights=np.count_nonzero(mm(U,E),axis=1)
            histogram+=np.bincount(weights,minlength=len(histogram))
        assert int(np.flatnonzero(histogram)[0])==r+1
        results.append(dict(parameters=[r*k-1,k,r+1],status='VERIFIED',
                            gram_rank=k,nonzero_words_checked=4**k-1,
                            block_gram_identity_verified=True))
    (ROOT/'repetition_parent_rule_independent_2026_11_16.json').write_text(json.dumps(dict(
        scope='Separate polynomial GF(4), exact J/A and symbolic block Gram form, full output words.',
        results=results),indent=2)+'\n')
    print('independently verified',len(results),'examples')
