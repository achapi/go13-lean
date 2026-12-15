from pathlib import Path
B={i for i,c in enumerate(''.join(Path('q_56.txt').read_text().split())) if c=='B'}
V=set(range(169)); E=V-B
def adj(x):
 return {y for y in V if abs(x//13-y//13)+abs(x%13-y%13)==1}
def flood(p,S):
 d={p:0}; q=[p]
 for x in q:
  for y in sorted(adj(x)&S-d.keys()):
   d[y]=d[x]+1;q.append(y)
 return d
def mask(S):return sum(1<<i for i in S)
U={p for p in E if not adj(p)&B}
side={}; rank={}; active=U.copy()
while len(active)>2:
 for p in sorted(active):
  for w in sorted(adj(p)):
   T=flood(w,E-{p}).keys()
   if not T&active:break
  else:continue
  side[p]=(w,mask(T));rank[p]=len(rank)+1;active.remove(p);break
 else:raise ValueError(active)
print('remaining',active)
A={};C={};D={};P={}
for x in B:
 d=flood(x,B)
 eyes=sorted(p for p in E if adj(p)<=B and adj(p)&d.keys())
 a,c=eyes[:2];A[x]=a;C[x]=c
 for t in [a,c]:
  y=min(adj(t)&d.keys(),key=d.get);D[x,t]=d[y]
  P[x,t]=next((z for z in adj(x)&B if flood(y,B)[z]<d[y]),x)
with open('Data.lean','w') as f:
 print('import Std\nnamespace Go13\nabbrev Pt := Fin 169\ndef bits : Nat :=',mask(B),file=f)
 for name,table in [('eyeA',A),('eyeB',C),('distA',{x:D[x,A[x]] for x in B}),('distB',{x:D[x,C[x]] for x in B}),('nextA',{x:P[x,A[x]] for x in B}),('nextB',{x:P[x,C[x]] for x in B}),('rank',rank),('tip',{x:y for x,(y,m) in side.items()}),('shore',{x:m for x,(y,m) in side.items()})]:
  ty='Nat' if name in ('distA','distB','rank','shore') else 'Pt'
  print('def',name,'(x : Pt) :',ty,':= (#[',','.join(str(table.get(i,0)) for i in range(169)),'] : Array',ty,')[x.val]!',file=f)
 print('end Go13',file=f)