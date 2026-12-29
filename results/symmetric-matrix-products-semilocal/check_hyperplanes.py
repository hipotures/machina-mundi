#!/usr/bin/env python3
"""Independent finite checks for the field theorem. Python 3, standard library only."""
from collections import Counter
from itertools import product, combinations

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def span(vectors):
    seen = {0}
    for v in vectors:
        seen |= {x ^ v for x in seen}
    return seen


def rank(vectors):
    return len(span(vectors)).bit_length() - 1


# A binary 2x2 matrix is a pair of rows in bits 0,1 and 2,3.
def matmul(a, b):
    row0, row1 = b & 3, b >> 2

    def apply(i):
        return ((a >> i) & 1) * row0 ^ ((a >> (i+1)) & 1) * row1

    return apply(0) | (apply(2) << 2)


def h(x):
    return ((x >> 1) ^ (x >> 2)) & 1


D = [1, 8, 15]
pairs = list(combinations(range(3), 2))


def koszul(X):
    return tuple(matmul(D[i], X[j]) ^ matmul(D[j], X[i]) for i, j in pairs)


# Construct the inverse from the original definition, without the coordinate formula for Phi.
phi = {}
for X in product(range(16), repeat=3):
    key = koszul(X)
    assert key not in phi
    phi[key] = sum(h(x) << i for i, x in enumerate(X))
assert len(phi) == 4096


def image(a, C):
    for b in range(8):
        yield phi[tuple(C * ((((a >> i) & (b >> j)) ^ ((a >> j) & (b >> i))) & 1)
                        for i, j in pairs)]


def pack(values):
    return sum(c << (4 * i) for i, c in enumerate(values))


# The eight possible target maps A -> AB_0 for symmetric B_0.
targets = {pack(matmul(d, b) for d in D) for b in range(16) if not h(b)}
assert len(targets) == 8

for L in range(1, 8):
    groups = {}
    for a in range(1, 8):
        allowed = {C for C in range(16) if set(image(a, C)) <= {0, L}}
        assert span(allowed) == allowed
        groups[a] = {pack(C * ((a >> i) & 1) for i in range(3)) for C in allowed}
    all_maps = span(x for family in groups.values() for x in family)
    possible = targets <= all_maps
    assert possible == (L.bit_count() == 1)
    if possible:
        assert sum(rank(s) for s in groups.values()) == rank(all_maps) == 6
        # The unique decomposition of each target in this direct sum forces
        # every dimension of each group. In particular the shared group has rank 2.
        forced = {}
        for a, family in groups.items():
            others = span(x for b, block in groups.items() if b != a for x in block)
            needed = set()
            for T in targets:
                choices = [x for x in family if (T ^ x) in others]
                assert len(choices) == 1
                needed.add(choices[0])
            assert needed == family
            forced[a] = rank(needed)
        assert forced[L] == 2 and sum(forced.values()) == 6
    print(f"L={L:03b}  dimension={rank(all_maps)}  covers symmetric target={possible}"
          + (f"  required dimensions={list(forced.values())}" if possible else ""))

# Independent interpolation check over Z[s,s^-1] with t=-s^-1.
# A dictionary maps each exponent to its nonzero integer coefficient.


def add(*terms):
    out = Counter()
    for f in terms:
        out.update(f)
    return {i: x for i, x in out.items() if x}


def scale(f, a):
    return {i: a*x for i, x in f.items() if a*x}


def mul(f, g):
    return add(*({i+j: x*y} for i, x in f.items() for j, y in g.items()))


def sub(f, g):
    return add(f, scale(g, -1))


s, t, one = {1: 1}, {-1: -1}, {0: 1}
den = sub(t, s)
basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
for (a, b, c), (u, v, w) in product(basis, repeat=2):
    def P(z):
        return mul(add(scale(one, a), scale(z, b)), add(scale(one, u), scale(z, v)))

    def Q(z):
        return mul(sub(scale(one, c), scale(z, b)), sub(scale(one, w), scale(z, v)))

    def intercept_num(F):
        return sub(mul(t, F(s)), mul(s, F(t)))

    T = add(scale(one, b*(u-w)), scale(add(s, t), b*v))
    outputs = [intercept_num(P), sub(sub(P(t), P(s)), mul(den, T)),
               add(sub(Q(s), Q(t)), mul(den, T)), intercept_num(Q)]
    target = [a*u+b*v, a*v+b*w, b*u+c*v, b*v+c*w]
    assert outputs == [scale(den, x) for x in target]
print("PASS: binary inverse on 4096 triples, all seven lines, and all 36 Laurent identities.")
