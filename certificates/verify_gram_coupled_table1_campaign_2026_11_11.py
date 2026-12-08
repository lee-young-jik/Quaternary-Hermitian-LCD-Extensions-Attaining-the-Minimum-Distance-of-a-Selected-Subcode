"""Independent GF(4) certification of the fresh baseline and refined reruns.
Uses a fresh polynomial multiplication table, no construction/search imports.
"""
import json
from pathlib import Path
import numpy as np
R=Path(__file__).resolve().parent

def mul(a,b):
 r=0
 while b:
  if b&1:r^=a
  b>>=1;a<<=1
  if a&4:a^=7
 return r
M=np.array([[mul(a,b) for b in range(4)] for a in range(4)],dtype=np.uint8)
def mm(A,B):
 C=np.zeros((len(A),len(B[0])),dtype=np.uint8)
 for i in range(len(B)):C^=M[A[:,i,None],B[None,i,:]]
 return C

def rank(G):
 A=G.copy();r=0
 for j in range(A.shape[1]):
  hit=next((i for i in range(r,len(A)) if A[i,j]),None)
  if hit is None:continue
  A[[r,hit]]=A[[hit,r]];A[r]=M[mul(int(A[r,j]),int(A[r,j])),A[r]]
  for i in range(len(A)):
   if i!=r:A[i]^=M[A[i,j],A[r]]
  r+=1
  if r==len(A):break
 return r

def check(q,method):
 run=q[method]
 if run['status']!='SUCCESS':return dict(status=run['status'])
 sol=run['solution'];G=np.array(q['input_generator'],dtype=np.uint8);J=run['removed_0based'];T=np.array(sol['row_basis'],dtype=np.uint8);A=np.array(sol['added_columns'],dtype=np.uint8);E=np.array(sol['generator'],dtype=np.uint8);k,n=E.shape
 assert np.array_equal(E,np.column_stack([mm(T,np.delete(G,J,axis=1)),A]))
 H=np.zeros((k,k),dtype=np.uint8)
 for i in range(k):
  for j in range(k):
   for a,b in zip(E[i],E[j]):H[i,j]^=mul(int(a),mul(int(b),int(b)))
 assert rank(E)==rank(H)==k
 ids=np.arange(1,4**k,dtype=np.uint32);W=np.zeros((len(ids),n),dtype=np.uint8)
 for i in range(k):W^=M[((ids>>(2*i))&3)[:,None],E[i][None,:]]
 w=np.count_nonzero(W,axis=1);hist=np.bincount(w,minlength=n+1);D=int(w.min());assert q['target'][:2]==[n,k] and D>=q['target'][2];assert hist[0]==0;assert np.all(np.any(E,axis=0))
 return dict(status='VERIFIED',parameters=[n,k,D],generator_rank=k,gram_rank=k,hermitian_gram=H.tolist(),weight_distribution={str(i):int(v) for i,v in enumerate(hist) if v},nonzero_messages_checked=len(ids),construction_identity=True,zero_coordinates=[])

if __name__=='__main__':
 data=json.loads((R/'gram_coupled_table1_campaign_2026_11_11.json').read_text());out=[]
 for q in data['results']:
  rec=dict(id=q['id'],target=q['target'],input_scope=q['input_scope'],baseline=check(q,'baseline'),coupled=check(q,'coupled'))
  if rec['baseline']['status']==rec['coupled']['status']=='VERIFIED':
   rec['same_parameters']=rec['baseline']['parameters']==rec['coupled']['parameters'];rec['same_generator']=q['baseline']['solution']['generator']==q['coupled']['solution']['generator'];rec['coupled_matches_archived_generator']=q['coupled']['same_generator_as_archive']
  out.append(rec)
 summary=dict(completed=len(out),baseline_verified=sum(x['baseline']['status']=='VERIFIED' for x in out),coupled_verified=sum(x['coupled']['status']=='VERIFIED' for x in out),results=out,scope='Independent polynomial GF(4) verification, including every nonzero message; excluded from selection timings.')
 (R/'gram_coupled_table1_independently_verified_2026_11_11.json').write_text(json.dumps(summary,indent=2)+'\n');print('Completed',summary['completed'],'baseline',summary['baseline_verified'],'coupled',summary['coupled_verified'])
