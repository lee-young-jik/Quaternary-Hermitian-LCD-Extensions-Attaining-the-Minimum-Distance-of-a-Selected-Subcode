"""Independent standard-library polynomial GF(4) certificate verifier.
No search or constructor module imports. Recomputes all nonzero messages.
"""
import json,itertools
from pathlib import Path
ROOT=Path(__file__).resolve().parent

def polynomial_mul(a,b):
    z=0
    for _ in range(2):
        if b&1:z^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return z
M=[[polynomial_mul(a,b) for b in range(4)] for a in range(4)]
def xorall(values):
    z=0
    for v in values:z^=v
    return z

def mm(A,B):return [[xorall(M[x][y] for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def dagger(A):return [[M[x][x] for x in col] for col in zip(*A)]
def rank(A):
    B=[row[:] for row in A];r=0
    if not B:return 0
    for j in range(len(B[0])):
        ids=[i for i in range(r,len(B)) if B[i][j]]
        if not ids:continue
        i=ids[0];B[r],B[i]=B[i],B[r];v=B[r][j];iv=M[v][v]
        B[r]=[M[iv][x] for x in B[r]]
        for i in range(len(B)):
            if i!=r:
                z=B[i][j];B[i]=[x^M[z][y] for x,y in zip(B[i],B[r])]
        r+=1
        if r==len(B):break
    return r

def weight(v):return sum(x!=0 for x in v)
def gram(A):return mm(A,dagger(A))
def verify(q):
    P,V,F,T,E=[q[key] for key in ['parent','space','auxiliary','orientation','output']]
    k=len(P);r=len(F);TF=mm(T,F);A=mm(V,TF)
    assert E==[p+a for p,a in zip(P,A)]
    assert rank(P)==rank(E)==k and rank(V)==rank(F)==rank(T)==r and r>=2
    H=gram(P);h=k-rank(H);b=rank(gram(F));hist=[0]*(len(E[0])+1);hist[0]=1
    parent_d=len(P[0])+1;d0=None;fibers={};checked=0
    hull_images=[];protected_hull=[]
    for u in itertools.product(range(4),repeat=k):
        if not any(u):continue
        checked+=1;u=list(u);wp=weight(mm([u],P)[0]);wE=weight(mm([u],E)[0]);hist[wE]+=1;parent_d=min(parent_d,wp)
        uv=mm([u],V)[0]
        if not any(mm([u],H)[0]):
            hull_images.append(uv)
            if not any(uv):protected_hull.append(u)
        if not any(uv):d0=min(d0,wp) if d0 is not None else wp;continue
        first=next(x for x in uv if x);scale=M[first][first]
        x=tuple(M[scale][v] for v in uv);fibers[x]=min(fibers.get(x,len(P[0])+1),wp)
    d=next(i for i in range(1,len(hist)) if hist[i]);aux_d=min(weight(mm([list(x)],F)[0]) for x in itertools.product(range(4),repeat=r) if any(x))
    profile=[dict(message=list(x),parent_minimum=v,gain=weight(mm([list(x)],TF)[0])) for x,v in sorted(fibers.items())]
    exact=min(([d0] if d0 is not None else [])+[a['parent_minimum']+a['gain'] for a in profile])
    assert len(fibers)==(4**r-1)//3 and exact==d
    assert q['parameters']==[len(E[0]),k,d] and q['parent_parameters']==[len(P[0]),k,parent_d]
    assert rank(gram(E))==k and h<=b and rank(hull_images)==h
    uniform=min(([d0] if d0 is not None else [])+[parent_d+aux_d])
    L,U=q['supplied_interval'];assert L<d<=U
    baseline=L;assert baseline<d
    assert q.get('comparison_interval',[baseline,U])==[baseline,U]
    return dict(parameters=q['parameters'],status='VERIFIED',nonzero_words_checked=checked,
        generator_rank=k,gram_rank=k,parent_hull=h,auxiliary_parameters=[len(F[0]),r,aux_d],
        auxiliary_gram_rank=b,protected_hull_intersection=rank(protected_hull),protected_distance=d0,
        classical_uniform_bound=uniform,exact_profile_distance=exact,histogram=hist,profile=profile,
        supplied_interval=[L,U],comparison_interval=[baseline,U],previous_project_best=q['previous_project_best'],
        additional_project_gain=d-q['previous_project_best'])

if __name__=='__main__':
    data=json.loads((ROOT/'profile_paper_results_2026_11_17.json').read_text());out=[]
    for q in data['results']:
        cert=verify(q);out.append(cert);print('VERIFIED',q['parameters'],flush=True)
    result=dict(scope='Independent polynomial GF(4), full nonzero-message enumeration, exact attachment/profile identity and full Gram rank. Both comparison endpoints come ONLY from the supplied CICAGO snapshot. Previous project distances are audit metadata, not the table baseline.',
        verified=len(out),additional_project_improvements=sum(q['additional_project_gain']>0 for q in out),results=out)
    (ROOT/'profile_paper_verified_2026_11_17.json').write_text(json.dumps(result,indent=2)+'\n')
    print('TOTAL',len(out),'additional project improvements',result['additional_project_improvements'])
