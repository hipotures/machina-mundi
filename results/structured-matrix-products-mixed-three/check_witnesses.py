#!/usr/bin/env python3
"""Check both flip-cpd formulas for the ordered mixed 3-by-3 product.

All 6 by 6 by 9 coefficients are compared as exact rational numbers.
The variables a1,...,a6 and b1,...,b6 are the upper entries in row order.
The coordinates c1,...,c9 give the entire product, also in row order.
"""
from fractions import Fraction
from itertools import combinations_with_replacement, product
from pathlib import Path
import re

DIRECTORY = Path(__file__).resolve().parent / "witnesses"
PAIRS = tuple(combinations_with_replacement(range(3), 2))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def linear(expr, symbol, size, allowed):
    """Parse a signed sum without evaluating any file contents as code."""
    token = re.compile(r"([+-])((?:[0-9]+(?:/[1-9][0-9]*)?)?)"
                       + symbol + r"([1-9][0-9]*)")
    require(bool(expr), "empty linear form")
    if expr[0] not in "+-":
        expr = "+" + expr
    pos = 0
    coeff = [Fraction(0)] * size
    while pos < len(expr):
        item = token.match(expr, pos)
        require(item is not None, f"invalid term in {expr} at offset {pos}")
        sign, value, index = item.groups()
        k = int(index) - 1
        require(0 <= k < size and coeff[k] == 0, f"index error in {expr}")
        coeff[k] = Fraction(sign + (value or "1"))
        require(coeff[k] != 0 and coeff[k].denominator in allowed,
                f"invalid coefficient {coeff[k]} in {expr}")
        pos = item.end()
    return coeff


def verify(filename, r, allowed):
    data = (DIRECTORY / filename).read_text(encoding="ascii")
    lines = ["".join(s.split()) for s in data.splitlines() if s.strip()]
    require(len(lines) == r + 9, f"expected {r} products and 9 outputs")
    U, V, W = [], [], []
    for i, line in enumerate(lines[:r], 1):
        m = re.fullmatch(rf"m{i}=\(([^()]+)\)\(([^()]+)\)", line)
        require(m is not None, f"bad product {i}")
        U.append(linear(m[1], "a", 6, allowed))
        V.append(linear(m[2], "b", 6, allowed))
    for k, line in enumerate(lines[r:], 1):
        require(line.startswith(f"c{k}="), f"bad output {k}")
        W.append(linear(line.partition("=")[2], "m", r, allowed))

    # Build the target on basis pairs directly by matrix multiplication.
    checked = 0
    for a, b in product(range(6), repeat=2):
        i, j = PAIRS[a]
        k, l = PAIRS[b]
        X = [[0] * 3 for _ in range(3)]
        Y = [[0] * 3 for _ in range(3)]
        X[i][j] = X[j][i] = 1
        Y[k][l] = 1
        if k != l:
            Y[l][k] = -1
        p = [U[s][a] * V[s][b] for s in range(r)]
        for row, col in product(range(3), repeat=2):
            c = 3 * row + col
            got = sum(W[c][s] * p[s] for s in range(r))
            expected = sum(X[row][h] * Y[h][col] for h in range(3))
            require(got == expected, f"{filename}: ({a},{b},{c}) {got} != {expected}")
            checked += 1
    print(f"{filename}: {checked}/324 coefficients agree, length {r}, "
          f"allowed denominators {sorted(allowed)}.")


if __name__ == "__main__":
    verify("sw-333-rank14-rec-0-2-1-q.txt", 14, {1, 2})
    verify("sw-333-rank15-rec-0-0-0-z.txt", 15, {1})
