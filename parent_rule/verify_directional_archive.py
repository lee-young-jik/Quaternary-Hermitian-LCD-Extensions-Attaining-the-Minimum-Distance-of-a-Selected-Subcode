"""Verify the exact directional extension criterion on saved generator matrices."""
import json
import numpy as np

from construct import HERE, M, distance, gram, independent_rank, mm, projective, rank, reduce_rows, star


def read(path):
    return json.loads(path.read_text())


def archived_blocks():
    original = read(HERE.parent/'certificates/profile_paper_results_2026_11_17.json')['results']
    for i, row in enumerate(original, 1):
        n = row['parent_parameters'][0]
        assert all(e[:n] == p for e, p in zip(row['output'], row['parent']))
        yield 'directional', i, row['parent'], [e[n:] for e in row['output']], row['parameters']
    for family in ('affine_orbit_certificates', 'affine_parent_results', 'affine_layer_scan'):
        data = read(HERE/(family+'.json'))
        for i, row in enumerate(data if isinstance(data,list) else data['records'], 1):
            P = row.get('parent_generator',row.get('generator'))
            yield family,i,P,row.get('added',row.get('appended')),row['output']
    repeats = read(HERE/'repeated_column_certificates.json')['best_by_cell']
    for i,row in enumerate(repeats,1):
        n=row['parent'][0]
        yield 'repeated',i,[e[:n] for e in row['generator']],[e[n:] for e in row['generator']],row['output']
    for i,row in enumerate(read(HERE/'certificates.json'),1):
        n=row['parent'][0]
        yield 'prefix',i,[e[:n] for e in row['generator']],[e[n:] for e in row['generator']],row['output']


def verify(parent, attachment, expected):
    P = np.asarray(parent,dtype=np.uint8)
    A = np.asarray(attachment,dtype=np.uint8)
    k,n = P.shape
    _, cols = reduce_rows(A)
    V = A[:,cols]
    _, rows = reduce_rows(V.T)
    reduced,_ = reduce_rows(np.column_stack((V[rows], A[rows])))
    F = reduced[:,len(cols):]
    assert np.array_equal(mm(V,F),A)
    messages = projective(k)
    weights = np.count_nonzero(mm(messages,P),axis=1)
    buckets = {}
    for u,w in zip(mm(messages,V),weights):
        nz = np.flatnonzero(u)
        if len(nz):
            scalar=u[nz[0]]
            u=M[M[scalar,scalar],u]
        key=tuple(u.tolist())
        buckets[key]=min(buckets.get(key,n+1),int(w))
    directions=np.array(list(buckets),dtype=np.uint8)
    gains=np.count_nonzero(mm(directions,F),axis=1)
    D=int(min(np.array(list(buckets.values())) + gains))
    E=np.column_stack((P,A)).tolist()
    assert rank(mm(P,star(P)) ^ mm(A,star(A)))==k
    assert np.asarray(gram(E)).tolist()==(mm(P,star(P)) ^ mm(A,star(A))).tolist()
    assert independent_rank(gram(E))==k and distance(E)==D
    assert expected==[len(E[0]),k,D]
    return dict(parent=[n,k,int(weights.min())],output=expected,attachment_rank=len(cols),
                protected_minimum=buckets.get((0,)*len(cols)))


if __name__ == '__main__':
    results=[]
    for family,i,P,A,expected in archived_blocks():
        r=verify(P,A,expected)
        results.append(dict(source=family,record=i,**r))
    (HERE/'directional_archive_audit.json').write_text(json.dumps(results,separators=(',',':'))+'\n')
    print('Verified',len(results),'extensions.')
