"""Independent polynomial GF(4) output and normal-form checks. No selector import."""
import json,sys
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parent;sys.path.insert(0,str(ROOT))
from verify_gram_coupled_table1_campaign_2026_11_11 import M,mul,rank,check

def mm(A,B):
 C=np.zeros((A.shape[0],B.shape[1]),dtype=np.uint8)
 for i in range(A.shape[1]):C^=M[A[:,i,None],B[None,i,:]]
 return C

def star(A):return M[A,A].T

def inv(A):
 n=len(A);B=np.hstack([A.copy(),np.eye(n,dtype=np.uint8)])
 for j in range(n):
  i=next(i for i in range(j,n) if B[i,j]);B[[i,j]]=B[[j,i]];v=int(B[j,j]);B[j]=M[mul(v,v),B[j]]
  for i in range(n):
   if i!=j:B[i]^=M[B[i,j],B[j]]
 return B[:,n:]

if __name__=='__main__':
 data=json.loads((ROOT/'run_final_table1_selector_2026_11_12.json').read_text());out=[]
 for row in data['results']:
  a=row['run'];v=dict(id=row['id'],target=row['target'],status=a['status'])
  if a['status']=='SUCCESS':
   converted=dict(input_generator=a['input']['parent_generator'],target=row['target'],coupled=dict(status='SUCCESS',solution=a['solution'],removed_0based=a['removed_0based']))
   cert=check(converted,'coupled');assert cert['status']=='VERIFIED';v['certificate']=cert
   nf=a['normal_form'];h=nf['h'];s=nf['s'];r=nf['r'];k=row['target'][1];m=k-h;B0=np.array(nf['B0'],dtype=np.uint8).reshape(h,h);R=np.array(nf['R'],dtype=np.uint8).reshape(h,r);C0=np.array(nf['C0'],dtype=np.uint8).reshape(m,h);Z=np.array(nf['Z'],dtype=np.uint8).reshape(m,r);A=np.array(a['solution']['added_columns'],dtype=np.uint8);T=np.array(a['solution']['row_basis'],dtype=np.uint8)
   assert np.array_equal(A,np.vstack([np.hstack([B0,mm(B0,R)]),np.hstack([C0,Z^mm(C0,R)])]));assert rank(B0)==h and rank(T)==k
   G=np.array(a['input']['parent_generator'],dtype=np.uint8);P0=mm(T,np.delete(G,a['removed_0based'],axis=1));H0=mm(P0,star(P0));assert not np.any(H0[:h]) and rank(H0)==m;H=H0[h:,h:];W=np.eye(r,dtype=np.uint8)^mm(star(R),R)^mm(mm(star(Z),inv(H)),Z);assert rank(W)==r
   v.update(normal_form_verified=True,reduced_gram_rank=r,hull_dimension=h,added_columns=s,removed_1based=[j+1 for j in a['removed_0based']],seconds=a['seconds'],selection_stats=a['selection_stats'])
  out.append(v)
 result=dict(completed=len(out),verified=sum(q['status']=='SUCCESS' for q in out),results=out,scope='Every nonzero message, full generator rank, full Gram rank, T invertibility, J/A identity, and reduced normal-form criterion independently checked. No search module imports.')
 (ROOT/'final_table1_selector_independently_verified_2026_11_12.json').write_text(json.dumps(result,indent=2)+'\n');print('verified',result['verified'],'/',result['completed'])
 for a in out:print(a['id'],a['status'],a.get('certificate',{}).get('parameters'),a.get('seconds'))
