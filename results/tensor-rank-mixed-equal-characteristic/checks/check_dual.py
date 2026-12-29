"""Independently build the binary relation at r = N^2 + 1 in Proposition 7.1.

Each factor is a bit vector. The first coordinate belongs to the two-term
relation. Coordinates 1 through N-1 belong to the auxiliary relation.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_global import bits, rk


def construct(n):
    assert n >= 1
    v = [(1 << n) - 2] + [1 << i for i in range(1, n)]
    w = [0] + v[1:]
    # The unmarked term in the original one-dimensional relation.
    terms = [(1, 1, 1)]
    # Retain all auxiliary arrows except the incoming star at zero.
    terms.extend(
        (v[i], v[j], w[i] ^ w[j]) for j in range(1, n) for i in range(n) if i != j
    )
    # Expand the transformation on every arrow i -> 0. Over F2 signs agree.
    for i in range(1, n):
        terms.append((1 ^ v[i], 1, w[i]))
        terms.append((v[i], v[0] ^ 1, w[i]))
    # The third factor of the marked term has accumulated all e_i.
    terms.append((1, 1, (1 << n) - 1))
    return terms


def check(n):
    terms = construct(n)
    r = n * n + 1
    assert len(terms) == r

    # Compare every coefficient modulo 2. A slice in the first factor
    # is encoded by one bit per coordinate of the last two factors.
    def pair(y, z):
        return sum(z << (j * n) for j in bits(y))

    sums = [0] * n
    for x, y, z in terms:
        for i in bits(x):
            sums[i] ^= pair(y, z)
    assert not any(sums)

    for i in range(3):
        assert rk(term[i] for term in terms) == n
        vectors = [pair(term[(i + 1) % 3], term[(i + 2) % 3]) for term in terms]
        vectors.sort(key=int.bit_count)
        assert rk(vectors) == r - n

    # Check the three upper estimates by exact integer arithmetic.
    assert r <= 3 * (r - n)
    assert (3 * n - 2) ** 2 < 9 * (r - n)
    assert all(u + ((3 * n - 1 - u) ** 2) // 4 <= n * n for u in range(n, 3 * n - 2))
    return 3 * (r - n)


if __name__ == "__main__":
    for n in range(1, 21):
        assert check(n) == 3 * (n * n + 1 - n)
    print("Binary constructions at N = 1 through 20 passed")
    value = check(165)
    assert value == 81183
    print("N = 165, length = 27226, pair dimensions = 27061 each, sum =", value)
