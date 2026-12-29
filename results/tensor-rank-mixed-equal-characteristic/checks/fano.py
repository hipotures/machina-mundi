"""Binary zero relation with obstructed lifting to Z/4."""

from itertools import product


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def unit(i, n=7):
    return tuple(int(i == j) for j in range(n))


def add(a, b):
    return tuple(x ^ y for x, y in zip(a, b))


def mul(a, b):
    return tuple(x * y for x in a for y in b)


def cube(x, y, z):
    return mul(mul(x, y), z)


def basis(cols):
    D = {}
    for j, c in enumerate(cols):
        w = sum((a % 2) << i for i, a in enumerate(c))
        while w:
            i = w.bit_length() - 1
            if i not in D:
                D[i] = (w, j)
                break
            w ^= D[i][0]
    return [j for w, j in D.values()]


def seed():
    X = list(product(range(2), repeat=3))[1:]
    Y = [unit(i) for i in range(7)]
    Z = [tuple(1 - dot(x, l) % 2 for l in X) for x in X]
    F = list(zip(X, Z, Z))
    for L, l in enumerate(X):
        i, j, k = [i for i, x in enumerate(X) if not dot(x, l) % 2]
        for a in (i, j, k):
            F.append((X[a], add(Z[a], unit(L)), unit(L)))
    G = [cube(l, u, u) for l, z, u in zip(X, Z, Y)]
    g = tuple(map(sum, zip(*G)))
    return F, g


def deletions(F):
    return [[mul(t[(i + 1) % 3], t[(i + 2) % 3]) for t in F] for i in range(3)]


def test(F, g):
    totals = tuple(map(sum, zip(*(cube(*t) for t in F))))
    assert not any(v % 2 for v in totals)
    C = tuple(v // 2 % 2 for v in totals)
    J = []
    for t in F:
        for i, v in enumerate(t):
            for j in range(len(v)):
                u = list(t)
                u[i] = unit(j, len(v))
                J.append(cube(*u))
    assert all(dot(g, w) % 2 == 0 for w in J)
    assert dot(g, C) % 2 == 1
    assert len(basis(J + [C])) == len(basis(J)) + 1
    assert [len(basis(col)) for col in deletions(F)] == [25, 14, 14]
    assert len(basis(J)) == 146
    assert dot(g, totals) == 18
    print("length", len(F), "dimensions", [len(basis(col)) for col in zip(*F)])
    print("deletion dimensions", [len(basis(col)) for col in deletions(F)])
    print("rank J, augmented rank", len(basis(J)), len(basis(J + [C])))
    print(
        "contraction with integer sum",
        dot(g, totals),
        "divided by two mod 2",
        dot(g, C) % 2,
    )


if __name__ == "__main__":
    test(*seed())
