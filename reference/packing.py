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
# All compatible sets containing the prefix are obtained by choosing
# a least remaining index i, then taking only later neighbors of i.
best = []


def search(prefix, remaining):
    global best
    if len(prefix) > len(best):
        best = prefix
    while len(prefix) + len(remaining) > len(best):
        i = min(remaining)
        remaining.remove(i)
        search(prefix + [i], remaining & N[i])


search([], set(range(80)))
print(len(best), best)
assert len(best) == 12
