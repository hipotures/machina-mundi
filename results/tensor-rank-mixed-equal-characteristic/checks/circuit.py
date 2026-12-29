"""Incidence encoding of a division-free integer straight-line program.
Standard library. The input parameter p must be prime. Calculations are exact.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from incidence import check_relation, dot


class Program:
    def __init__(self):
        self.values = {0, 1}
        self.ops = []

    def step(self, x, op, y):
        assert x in self.values and y in self.values
        z = {"+": x + y, "-": x - y, "*": x * y}[op]
        if z not in self.values:
            self.ops.append((x, op, y, z))
            self.values.add(z)
        return z


def horner(n, B):
    assert 2 <= B <= n
    digits = []
    while n:
        n, d = divmod(n, B)
        digits.append(d)
    f = Program()
    for i in range(2, B + 1):
        f.step(i - 1, "+", 1)
    x = digits.pop()
    while digits:
        x = f.step(x, "*", B)
        x = f.step(x, "+", digits.pop())
    return f, x


def power_of_two(e, sign=0):
    assert e >= 1
    f = Program()
    x = two = f.step(1, "+", 1)
    for bit in bin(e)[3:]:
        x = f.step(x, "*", x)
        if bit == "1":
            x = f.step(x, "*", two)
    if sign:
        x = f.step(x, "+" if sign == 1 else "-", 1)
    return f, x


def incidence_grid(p, f, m):
    if m not in f.values or m % p or (m // p) % p == 0:
        raise ValueError("Need a computed integer of p-adic valuation one")
    X, Y, U = (1, 0, 0), (0, 1, 0), (1, 1, 0)
    V = lambda i: (1, 0, -i % p)
    H = lambda i: (0, 1, -i % p)
    L = lambda i: (-1 % p, 1, -i % p)
    S = lambda j: (-j % p, 1, 0)
    I = {(v, (0, 0, 1)) for v in (X, Y, U)}
    I.add((U, L(0)))
    labels = {v % p for v in f.values}
    for i in labels:
        I.update([(Y, V(i)), (X, H(i))])
        I.update(((i, i, 1), l) for l in (V(i), H(i), L(0)))
    for x, op, y, z in f.ops:
        i, j, k = x % p, y % p, z % p
        if op == "-":
            i, k = k, i
        if op == "*":
            line = S(j)
            I.add(((0, 0, 1), line))
            I.update(((1, j, 1), l) for l in (V(1), H(j), line))
        else:
            line = L(j)
            I.add((U, line))
            I.update(((0, j, 1), l) for l in (V(0), H(j), line))
        I.update(((i, k, 1), l) for l in (V(i), H(k), line))
    assert all(dot(x, l) % p == 0 for x, l in I)
    A = sorted({x for x, l in I})
    B = sorted({l for x, l in I})
    assert len(A) + len(I) <= 7 + 6 * len(labels) + 9 * len(f.ops)
    assert len(A) + len(I) <= 15 * len(f.ops) + 13
    return A, B, sorted((A.index(x), B.index(l)) for x, l in I)


def verify(p, fx, tag):
    f, x = fx
    grid = incidence_grid(p, f, x)
    _rank, size, value = check_relation(p, *grid)
    assert size <= 15 * len(f.ops) + 13 and value == 1
    print(
        f"{tag:12} p={p}, steps={len(f.ops)}, |P|+|I|={len(grid[0]) + len(grid[2])}, length={size}, g(C)={value}"
    )
    return size


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    ct = 0
    for p in (
        2,
        3,
        5,
        7,
        11,
        13,
        17,
        19,
        23,
        29,
        31,
        37,
        41,
        43,
        47,
        53,
        59,
        61,
        67,
        71,
        73,
        79,
        83,
        89,
        97,
        101,
    ):
        for B in range(2, min(p, 7) + 1):
            f, x = horner(p, B)
            assert x == p
            grid = incidence_grid(p, f, x)
            check_relation(p, *grid)
            ct += 1
    print("Horner tests including binary and small fields:", ct)
    for p in (2, 3, 5, 7, 11):
        # Multiple of valuation one, negative value and merged labels.
        f, x = horner(p * (p + 1), 2)
        verify(p, (f, f.step(0, "-", x)), "negative")
        for bad in (0, 1, f.step(x, "*", x)):
            try:
                incidence_grid(p, f, bad)
            except ValueError:
                continue
            raise AssertionError("bad witness accepted")
    for p in (65537, 2147483647):
        bits = p.bit_length() - 1
        B = max(2, 1 << (bits.bit_length() // 2))
        verify(p, horner(p, B), "Horner")
    for e, sign in [
        (4, 1),
        (8, 1),
        (16, 1),
        (5, -1),
        (7, -1),
        (31, -1),
        (61, -1),
        (127, -1),
    ]:
        p = 2**e + sign
        verify(p, power_of_two(e, sign), "power")
    # 2^11 - 1 = 23 * 89. One program certifies two distinct characteristics.
    for p in (23, 89):
        verify(p, power_of_two(11, -1), "same program")


if __name__ == "__main__":
    main()
