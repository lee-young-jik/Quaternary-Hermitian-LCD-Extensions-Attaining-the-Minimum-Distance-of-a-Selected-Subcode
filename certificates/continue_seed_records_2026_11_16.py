"""Continue verified seed outputs by deterministic one/two-column selection.

No randomized restart or saved successful added columns. Full distance layers
are prepared per parent; every returned output is checked exactly. Supplied
table improvements are distinguished from previously recorded local results.
"""
import itertools,json,sys,hashlib,time
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parent;sys.path.insert(0,str(ROOT))
from verify_final_table1_selector_2026_11_12 import mm,star,rank,inv

def projective(k):
    # Vectorized lexicographic messages without constructing 4**k Python tuples.
    ids=np.arange(1,4**k,dtype=np.uint64)
    U=np.column_stack([((ids//4**i)%4).astype(np.uint8) for i in range(k-1,-1,-1)])
    first=np.argmax(U!=0,axis=1)
    return U[U[np.arange(len(U)),first]==1]

def extend(E,U,w,steps):
    n=E.shape[1];k=E.shape[0];D=int(w.min());low=U[w==D];candidates=[]
    for j in range(0,len(U),512):
        values=mm(low,U[j:j+512].T)
        candidates.extend((j+np.flatnonzero(np.all(values!=0,axis=0))).tolist())
    if not candidates:return None,dict(reason='NO_COLUMN_HITS_ALL_MINIMUM_MESSAGES',candidate_count=0)
    C=U[candidates];Hi=inv(mm(E,star(E)));Q=mm(star(C.T),Hi)
    norm=np.array([mm(Q[i:i+1],C[i,:,None])[0,0] for i in range(len(C))],dtype=np.uint8)
    if steps==1:
        good=np.flatnonzero(norm==0)
        if not len(good):return None,dict(reason='ALL_MINIMUM_SEPARATORS_BREAK_SINGLE_COLUMN_LCD',candidate_count=len(C))
        A=C[good[0],:,None]
    else:
        Z=mm(U[w==D+1],C.T)==0;A=None
        for i in range(len(C)):
            valid=~np.any(Z[:,i,None]&Z[:,i:],axis=0)
            cross=mm(Q[i:i+1],C[i:].T)[0]
            det=((1^norm[i])&(1^norm[i:]))^(cross!=0)
            js=np.flatnonzero(valid&(det==1))
            if len(js):A=C[[i,i+int(js[0])]].T;break
        if A is None:return None,dict(reason='ALL_COLUMN_PAIRS_EXCLUDED',candidate_count=len(C))
    F=np.column_stack([E,A]);dist=int(np.count_nonzero(mm(U,F),axis=1).min())
    assert dist>=D+steps and rank(mm(F,star(F)))==k
    return F,dict(added_columns=A.tolist(),candidate_count=len(C),parameters=[n+steps,k,dist])

if __name__=='__main__':
    cells=json.loads((ROOT/'cicago_user_cells_2026_11_13.json').read_text())['cells'];lookup={(c['n'],c['k']):c for c in cells}
    previous=json.loads((ROOT/'paper_verified_improvements_table_2026_11_16.json').read_text())['rows']
    best={(c['n'],c['k']):c['lower_d'] for c in cells}
    for q in previous:
        n,k,d=q['result'];best[n,k]=max(best.get((n,k),0),d)
    queue=[];seen=set();Ucache={};runs=[];successes=[];start=time.perf_counter()
    for path in sorted(ROOT.glob('public_seed*_to_lcd*_2026_11_15.json')):
        q=json.loads(path.read_text())
        if q['output_parameters'][1]>9:continue
        for key in ('parent_generator','output_generator'):
            queue.append((np.array(q[key],dtype=np.uint8),path.name+':'+key,0))
    prior=json.loads((ROOT/'two_column_distance_lcd_extension_campaign_2026_11_16.json').read_text())
    for q in prior['results']:
        if q['status']=='SUCCESS':queue.append((np.array(q['output_generator'],dtype=np.uint8),'previous_pair:'+str(q['parameters']),0))
    while queue:
        E,source,depth=queue.pop(0);k,n=E.shape;key=hashlib.sha256(E.tobytes()).hexdigest()
        if key in seen or n>=60 or depth>=3:continue
        seen.add(key)
        if k not in Ucache:Ucache[k]=projective(k)
        U=Ucache[k];w=np.count_nonzero(mm(U,E),axis=1);D=int(w.min())
        for steps in (1,2):
            if n+steps>60:continue
            F,detail=extend(E,U,w,steps)
            run=dict(input_parameters=[n,k,D],source=source,steps=steps,depth=depth,**detail)
            if F is None:
                run['status']='EXCLUDED_FIXED_PARENT';runs.append(run);continue
            N,K,delta=detail['parameters'];cell=lookup.get((N,K));old=best.get((N,K),0)
            detail.update(parent_generator=E.tolist(),output_generator=F.tolist(),source=source,
                          parent_parameters=[n,k,D],supplied_table_interval=[cell['lower_d'],cell['upper_d']] if cell else None,
                          previous_local_best=old,additional_local_gain=delta-old,
                          supplied_table_gain=delta-cell['lower_d'] if cell else None)
            successes.append(detail);run.update(status='SUCCESS',additional_local_gain=delta-old);runs.append(run)
            if delta>old:
                best[N,K]=delta
                print('ADDITIONAL', [n,k,D],'->',[N,K,delta],'old best',old,'table',detail['supplied_table_interval'],flush=True)
            queue.append((F,'continued:'+str(detail['parameters']),depth+1))
    out=dict(scope='Deterministic continuation of fixed known seed-derived matrices. Local gain compared with previous ten reported output pairs and supplied table; worldwide priority unconfirmed.',
             parents_checked=len(seen),runs=runs,successes=successes,seconds=time.perf_counter()-start)
    (ROOT/'continued_seed_record_campaign_2026_11_16.json').write_text(json.dumps(out,indent=2)+'\n')
    print('completed',len(seen),'parents',len(successes),'successes','seconds',out['seconds'],flush=True)
