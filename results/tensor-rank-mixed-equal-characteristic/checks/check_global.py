"""Construct actual low binary triples and check all three pair ranks by bit elimination."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fano


def bits(x):
    while x:
        v = x & -x
        yield v.bit_length() - 1
        x -= v


def rk(vectors):
    piv = {}
    for v in vectors:
        while v:
            h = v.bit_length()
            if h in piv:
                v ^= piv[h]
            else:
                piv[h] = v
                break
    return len(piv)


def balanced():
    f, _g = fano.seed()

    def pack(x):
        return sum(a << i for i, a in enumerate(x))

    F = [(pack(x), pack(y) | (1 << (6 + pack(x))), pack(z)) for x, y, z in f]
    # The seven B coordinates for points are indexed here by the binary point.
    idx = list(range(7)) + list(range(7, 28, 3))
    for k, dim in [(0, 3), (2, 7)]:
        base = []
        for i in idx:
            v = F[i][k]
            if rk(base + [v]) > len(base):
                base.append(v)
            else:
                term = list(F[i])
                term[k] |= 1 << dim
                F[i] = tuple(term)
                term[k] = 1 << dim
                F.append(tuple(term))
                dim += 1
        assert dim == 14
    assert len(F) == 46 and all(rk(F[i][k] for i in idx) == 14 for k in range(3))
    return F, idx


def auxiliary(t, n):
    v = [(1 << t) - 1] + [1 << i for i in range(t)]
    w = [0] + v[1:]
    return {
        (i, j): (v[i] << n, v[j] << n, (w[i] ^ w[j]) << n)
        for i in range(t + 1)
        for j in range(t + 1)
        if i != j
    }


def plan(t, n):
    assert t >= 3 * n
    for j in range(n):
        for i in range(t + 1):
            if i != j:
                yield 0, j, (i, j + 2 * n if (j - i) % (t + 1) <= n else j)
    for c in range(1, n + 1):
        for i in range(1, t + 1):
            yield 1, c - 1, (i, (i + c) % (t + 1))


def check(b, t, steps):
    frame, idx = balanced()
    n = 14 * b
    N = n + t
    F = [tuple(a << (14 * j) for a in term) for j in range(b) for term in frame]
    marked = [i + 46 * j for j in range(b) for i in idx]
    aux = auxiliary(t, n)
    for l, (reverse, h, edge) in enumerate(plan(t, n)):
        if l == steps:
            break
        i = marked[h]
        x, y, z = F[i]
        u, v, w = aux.pop(edge)
        if not reverse:
            F[i] = (x, y, z ^ w)
            F.extend([(x ^ u, y, w), (u, v ^ y, w)])
        else:
            F[i] = (x, y ^ v, z)
            F.extend([(u, v, w ^ z), (u ^ x, v, z)])
    F.extend(aux.values())
    r = len(F)
    assert r == 46 * b + t * (t + 1) + steps
    assert all(rk(row[i] for row in F) == N for i in range(3))
    # Project simultaneously onto the direct sum of the b Fano relations.
    # Check every retained triple. For an extra term with one zero factor,
    # its surviving pair must come from the SAME original triple.
    mask = tuple(sum(m << (14 * j) for j in range(b)) for m in (7, 127, 127))
    originals = {
        46 * j + i: tuple(sum(a << (14 * j + h) for h, a in enumerate(v)) for v in term)
        for j in range(b)
        for i, term in enumerate(fano.seed()[0])
    }
    allowed = {
        tuple(0 if i == pos else x for i, x in enumerate(term))
        for pos in range(3)
        for term in originals.values()
    }
    for i, term in enumerate(F):
        row = tuple(v & m for v, m in zip(term, mask))
        if i in originals:
            assert row == originals[i]
        else:
            assert row.count(0) >= 2 or row in allowed

    def pair(y, z):
        return sum(z << (N * i) for i in bits(y))

    # Verify zero relation by all slices, independently of the flip identities.
    total = [0] * N
    for x, y, z in F:
        yz = pair(y, z)
        for i in bits(x):
            total[i] ^= yz
    assert not any(total)
    # Start elimination with the sparsest rows.
    ranks = []
    for i in range(3):
        F.sort(key=lambda t: t[(i + 1) % 3].bit_count() * t[(i + 2) % 3].bit_count())
        ranks.append(rk(pair(row[(i + 1) % 3], row[(i + 2) % 3]) for row in F))
    assert ranks == [r - N] * 3
    print(
        f"b={b}, t={t}, flips={steps}, r={r}, N={N}, pair ranks={ranks}, mixed lower bound={sum(ranks) + b}"
    )
    return r, sum(ranks) + b


if __name__ == "__main__":
    check(1, 42, 0)
    check(1, 42, 14 * 42 + 1)
    check(1, 44, 2 * 14 * 44)
    check(2, 84, 2 * 28 * 84 - 17)
    assert check(1, 151, 2 * 14 * 151) == (27226, 81184)
