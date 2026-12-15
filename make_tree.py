"""Generate hints for the balanced tree. Lean verifies intervals, rules and actual clauses."""
from pathlib import Path
nodes=[]
rules=[]
def block(l,r):
    if r-l==1:
        return [l]
    start=len(nodes)
    nodes.extend((l,r,j) for j in range(1,r-l+1))
    return list(range(169+start,169+len(nodes)))
def build(l,r,out):
    if r-l==1: return
    m=(l+r+1)//2
    a=block(l,m)
    b=block(m,r)
    for x in (b,a):
        for i,v in enumerate(x): rules.append((v,out[i]))
    for i,u in enumerate(a):
        for j,v in enumerate(b): rules.append((u,v,out[i+j+1]))
    build(m,r,b)
    build(l,m,a)
root=block(0,169)
build(0,169,root)
rules.append((root[55],))
def dump(name,rows):
    Path(__file__).with_name(name).write_text('\n'.join(' '.join(map(str,row)) for row in rows))
dump('tree-nodes.txt',nodes)
dump('tree-steps.txt',rules)
print(len(nodes),len(rules))
