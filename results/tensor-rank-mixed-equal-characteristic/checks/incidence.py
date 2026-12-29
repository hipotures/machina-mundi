"""Verify the obstruction and the tensor identity exactly for PG(2,p)."""

from collections import defaultdict
from itertools import product


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def eliminate(p, rows):
    # Sparse elimination, also tracking the linear combination of incidence rows.
    pivots = {}
    witness = None

    def axpy(x, y, a):
        for i, b in y.items():
            w = (x.get(i, 0) + a * b) % p
            if w:
                x[i] = w
            else:
                x.pop(i, None)

    for i, (v, c) in enumerate(rows):
        coeff = {i: 1}
        while v:
            j = min(v)
            u = v[j]
            if j not in pivots:
                h = pow(u, -1, p)
                pivots[j] = (
                    {k: w * h % p for k, w in v.items()},
                    c * h % p,
                    {k: w * h % p for k, w in coeff.items()},
                )
                break
            a, b, z = pivots[j]
            axpy(v, a, -u)
            axpy(coeff, z, -u)
            c = (c - u * b) % p
        if not v and c and witness is None:
            witness = {k: w * pow(c, -1, p) % p for k, w in coeff.items()}
    assert witness
    return len(pivots), witness


def grid(p):
    # Build exactly the incidences used by the addition chain.
    steps = []
    u = 1
    for bit in bin(p)[3:]:
        steps.append((u, u))
        u *= 2
        if bit == "1":
            steps.append((u, 1))
            u += 1
    assert u == p
    S = {0, 1} | {(i + j) % p for i, j in steps}
    X, Y, U = (1, 0, 0), (0, 1, 0), (1, 1, 0)
    V = lambda i: (1, 0, -i % p)
    H = lambda i: (0, 1, -i % p)
    L = lambda i: (-1 % p, 1, -i % p)
    I = {(v, (0, 0, 1)) for v in (X, Y, U)}
    for i in S:
        I.update([(Y, V(i)), (X, H(i)), (U, L(i))])
        I.update(((i, i, 1), l) for l in (V(i), H(i), L(0)))
        I.update(((0, i, 1), l) for l in (V(0), H(i), L(i)))
    for i, j in steps:
        z = (i + j) % p
        I.update(((i, z, 1), l) for l in (V(i), H(z), L(j)))
    assert all(dot(x, l) % p == 0 for x, l in I)
    A = sorted({x for x, l in I})
    B = sorted({l for x, l in I})
    assert len(A) + len(I) <= 15 * len(steps) + 17
    return A, B, sorted((A.index(x), B.index(l)) for x, l in I)


def check(p, short=False):
    if short:
        pts, lines, edges = grid(p)
    else:
        pts = [
            x for x in product(range(p), repeat=3) if next((j for j in x if j), 0) == 1
        ]
        lines = pts
        edges = [
            (i, j)
            for i, x in enumerate(pts)
            for j, l in enumerate(lines)
            if dot(x, l) % p == 0
        ]
        assert len(pts) == p * p + p + 1 and len(edges) == len(pts) * (p + 1)
    rank, size, g = check_relation(p, pts, lines, edges)
    print(
        f"{short=}, p={p}, incidence rank {rank} -> {rank + 1}, relation length {size}, g(C)={g}"
    )


def check_relation(p, pts, lines, edges):
    n = len(pts)
    m = len(lines)

    def rows():
        for i, j in edges:
            v = {3 * i + h: a for h, a in enumerate(lines[j]) if a}
            v.update({3 * (n + j) + h: a for h, a in enumerate(pts[i]) if a})
            yield v, dot(pts[i], lines[j]) // p % p

    rank, w = eliminate(p, rows())
    a = {edges[t]: c for t, c in w.items()}
    assert sum(c * (dot(pts[i], lines[j]) // p) for (i, j), c in a.items()) % p == 1
    for i in range(max(n, m)):
        for h in range(3):
            assert sum(a.get((i, j), 0) * lines[j][h] for j in range(m)) % p == 0
            assert sum(a.get((j, i), 0) * pts[j][h] for j in range(n)) % p == 0
    triples = []
    for i, x in enumerate(pts):
        y = {j: c for (k, j), c in a.items() if k == i}
        if not y:
            continue
        assert len(y) >= 3
        triples.append((x, y, {j: 1 for j in y}))
        for j in y:
            triples.append((x, {k: p - c for k, c in y.items() if k != j}, {j: 1}))
    total = defaultdict(int)
    for x, y, z in triples:
        assert all(dot(x, lines[u]) % p == 0 for u in set(y) | set(z))
        for h in range(3):
            assert sum(lines[u][h] * y[u] * z.get(u, 0) for u in y) % p == 0
            for j, b in y.items():
                for k, c in z.items():
                    total[h, j, k] += x[h] * b * c
    assert all(v % p == 0 for v in total.values())
    g = sum((v // p) * lines[j][h] for (h, j, k), v in total.items() if j == k) % p
    assert g == 1
    return rank, len(triples), g


if __name__ == "__main__":
    for p in (2, 3, 5, 7, 11):
        check(p)

    for p in (2, 3, 5, 7, 11, 101, 65537, 2147483647):
        check(p, True)
