n = 13


def rot(p):
    x, y = p
    return n - 1 - y, x


def flip(p):
    x, y = p
    return n - 1 - x, y


def f(p, r):
    if r >= 4:
        p = flip(p)
    for i in range(r % 4):
        p = rot(p)
    return p


L = []
for r in range(8):
    for i in range(1, 11):
        p = {}
        for y, row in enumerate(["MBaaa", "BMBaa", " BMB ", "  B  "]):
            for x, c in enumerate(row):
                if c == " " or x + i - 1 >= n:
                    continue
                p[f((x + i - 1, y), r)] = c
        if i >= 2:
            p[f((i - 2, 0), r)] = "B"
        L.append((p, f((i + 2, 0), r), f((i + 1, 1), r), f((i, 0), r)))


def ok(a, b):
    p, z, x, y = a
    q, w, u, v = b
    return (
        z != w
        and x != u
        and all(q.get(k, c) == c for k, c in p.items())
        and x not in [v]
        and u not in [y]
    )


N = [{j for j in range(i + 1, len(L)) if ok(a, L[j])} for i, a in enumerate(L)]
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from itertools import combinations, product
import sys, time

K = int(sys.argv[1])
assert 4 <= K <= 12
start = time.time()
F = []
top = 169


def fresh():
    global top
    top += 1
    return top


def gate(A):
    a = fresh()
    for v in A:
        F.append([-a, v])
    F.append([a] + [-v for v in A])
    return a


def OR(A):
    return -gate([-a for a in A])


def cap(A, k):
    global top
    if k >= len(A):
        return
    d = CardEnc.atmost(
        A,
        k,
        top_id=top,
        encoding=EncType.totalizer if len(A) < 200 else EncType.seqcounter,
    )
    F.extend(d.clauses)
    top = max(top, d.nv)


P = list(product(range(13), repeat=2))
B = {p: i + 1 for i, p in enumerate(P)}
adj = {p: [q for q in P if sum(abs(x - y) for x, y in zip(p, q)) == 1] for p in P}
M = {p: gate([-B[p]] + [B[q] for q in adj[p]]) for p in P}
W = {p: fresh() for p in P}
cost = []
for p in P:
    if len(adj[p]) < 4:
        F.append([-B[p], W[p]])
    for q in P:
        if max(abs(x - y) for x, y in zip(p, q)) == 1:
            F.append([-W[p], -B[q], W[q]])
    if len(adj[p]) == 2:
        cost.extend([B[p]] * 4)
for x, y in P:
    if x in (0, 12) or y in (0, 12):
        continue
    z = x, y
    marks = []
    turn = []
    for a, b in product([-1, 1], repeat=2):
        u = x + a, y + b
        base = [-B[z], -B[x + a, y], -B[x, y + b], B[u]]
        turn.append(gate(base + [W[u]]))
        if (x + 2 * a, y + b) in M and (x + a, y + 2 * b) in M:
            marks.append(gate(base + [M[x + 2 * a, y + b], M[x + a, y + 2 * b]]))
    t = OR(turn)
    cost.append(gate([t, -OR(marks)]))
    cost.append(gate([t, -OR([gate(pair) for pair in combinations(marks, 2)])]))
for x, y in P:
    if x < 12 and y < 12:
        cost.extend([gate([B[x, y], B[x + 1, y], B[x, y + 1], B[x + 1, y + 1]])] * 4)
cap(cost, K - 4)
cap(list(B.values()), 55)
A = [fresh() for _ in L]
for i, (p, z, x, y) in enumerate(L):
    for q, c in p.items():
        F.append([-A[i], B[q] if c == "B" else M[q] if c == "M" else -B[q]])
    for j in range(i + 1, len(L)):
        if j not in N[i]:
            F.append([-A[i], -A[j]])
# orbit representative: some selected pattern in first ten
F.append(A[:10])
# small black components
layer = {frozenset([p]) for p in P}


def comps(S):
    S = set(S)
    while S:
        q = [S.pop()]
        for v in q:
            for u in adj[v]:
                if u in S:
                    q.append(u)
                    S.remove(u)
        yield q


def border(C):
    return set().union(*(adj[p] for p in C)) - set(C)


G = {}
for size in range(1, 5):
    nxt = set()
    for C in layer:
        bd = border(C)
        if size < 4:
            for q in bd:
                nxt.add(C | {q})
        clause = [-B[p] for p in C] + [B[p] for p in bd]
        gs = []
        for e in comps(bd):
            R = frozenset(border(e) - C - bd)
            if R not in G:
                G[R] = gate([B[p] for p in R])
            gs.append(G[R])
        for j in range(len(gs)):
            F.append(clause + gs[:j] + gs[j + 1 :])
    layer = nxt
print(K, len(F), top, time.time() - start, flush=True)
# local white conditions
for parity in (0, 1):
    labels = {p: [fresh() for _ in range(8)] for p in P}
    for p in P:
        for q in adj[p]:
            if p < q:
                for a, b in zip(labels[p], labels[q]):
                    F.extend([[B[p], B[q], a, -b], [B[p], B[q], -a, b]])
        if sum(p) % 2 != parity:
            continue
        x, y = p
        diag = [B[q] for q in P if abs(q[0] - x) == abs(q[1] - y) == 1]
        for omit in (diag if len(diag) == 4 else [0]):
            c = [B[p]] + [B[q] for q in adj[p]] + [v for v in diag if v != omit]
            for j, a in enumerate(labels[p]):
                F.append(c + [a if B[p] >> j & 1 else -a])
rim = [f((i, 0), r) for r in range(4) for i in range(12)]


# Distinct filled rim intervals that join through B cost two units per join.
# root is first position of a rim run, cyclic predecessor is empty non-M.
def rim_pair(i):
    return (rim[i - 2], rim[i - 1])


R = {
    p: gate(
        [
            OR([B[p], M[p]]),
            -B[rim[i - 1]],
            -M[rim[i - 1]],
            -gate(
                [B[rim[i - 3]], -B[rim[i - 2]], B[p]]
                + [B[q] for w in rim_pair(i) for q in adj[w] if q not in rim]
            ),
        ]
    )
    for i, p in enumerate(rim)
}
# M in filled rim run has B predecessor, so root always B
labels = {p: [fresh() for _ in range(6)] for p in P}
for p in P:
    for q in P:
        if p < q and max(abs(x - y) for x, y in zip(p, q)) == 1:
            for a, b in zip(labels[p], labels[q]):
                F.extend([[-B[p], -B[q], a, -b], [-B[p], -B[q], -a, b]])
for i, p in enumerate(rim):
    loss = fresh()
    cost.extend([loss] * 2)
    for j, a in enumerate(labels[p]):
        F.append([-R[p], loss, a if (i ^ (i >> 1)) >> j & 1 else -a])
cap(cost, K - 4)
# order according to rim location
ix = sorted(range(80), key=lambda i: rim.index(L[i][1]))
d = CardEnc.atleast([A[i] for i in ix], K, top_id=top, encoding=EncType.seqcounter)
F.extend(d.clauses)
top = d.nv
# lex leader on pattern bits
for r in range(1, 8):
    p = fresh()
    F.append([p])
    for i in range(80):
        j = next(j for j in range(80) if tuple(f(v, r) for v in L[i][1:]) == L[j][1:])
        if i == j:
            continue
        F.append([-p, A[i], -A[j]])
        q = fresh()
        F.extend([[-p, -A[i], -A[j], q], [-p, A[i], A[j], q]])
        p = q
print("start", K, top, len(F))
from pysat.formula import CNF
from pathlib import Path

prefix = Path(__file__).resolve().parent / str(K)
CNF(from_clauses=F).to_file(str(prefix) + ".cnf")
if "--cnf-only" in sys.argv:
    sys.exit(0)
with Solver(name="cadical195", bootstrap_with=F, with_proof=True) as solver:
    if solver.solve():
        m = set(solver.get_model())
        print("model", K, [j for j in range(80) if A[j] in m], time.time() - start)
        for y in range(13):
            print(
                "".join(
                    "B" if B[x, y] in m else "o" if M[x, y] in m else "."
                    for x in range(13)
                )
            )
        sys.exit(1)
    print("UNSAT", K, time.time() - start, solver.accum_stats())
    with open(str(prefix) + ".drat", "w") as proof:
        for line in solver.get_proof():
            print(line, file=proof)
