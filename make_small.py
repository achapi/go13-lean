"""Extract untrusted hints. Lean checks both the hints and all reconstructed clauses."""
from pathlib import Path
from itertools import groupby
here = Path(__file__).resolve().parent
rows = [list(map(int, l.split()[:-1])) for l in (here/'cnf/4.cnf').read_text().splitlines()[1:]][30808:64061]
def pt(i):
    x,y=divmod(abs(i)-1,13)
    return 13*y+x
def near(p,q):
    return abs(p%13-q%13)+abs(p//13-q//13)==1
def reach(C,x):
    s={x}
    for _ in range(4):
        s |= {y for y in C if any(near(y,z) for z in s)}
    return s
def fmt(xs):
    return ' '.join(map(str,xs))
gates=[]
ops=[]
groups=0
prev=None
for row in rows:
    if abs(row[0])>169:
        if row[0]>0:
            assert row[0]==4008+len(gates)
            ops.append(str(len(gates)))
            gates.append([pt(x) for x in row[1:]])
        continue
    C=[pt(x) for x in row if x<0]
    D=[pt(x) for x in row if 0<x<=169]
    ids=[x-4008 for x in row if x>169]
    if prev!=(C,D):
        groups+=1
        prev=C,D
        assert reach(C,C[0])==set(C)
        seen={z:reach(D,z) for z in D}
    bad=[z for z in D if not any(all(t not in C+D and any(near(y,t) for y in seen[z]) for t in gates[g]) for g in ids)]
    drop=next((p for p in D if all(p in seen[z] for z in bad)), None)
    assert drop is not None
    ops.append('|'.join((str(drop),fmt(C),fmt(D),fmt(ids))))
assert len(gates)==3357 and len(ops)==21221
(here/'small-gates.txt').write_text('\n'.join(map(fmt,gates)))
(here/'small-rows.txt').write_text('\n'.join(ops))
print(groups,len(gates),len(ops))
