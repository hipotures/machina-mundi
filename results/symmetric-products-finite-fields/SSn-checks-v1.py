#!/usr/bin/env python3
"""SSn, version 1. Standalone numerical checks. Python 3.10+ and its standard library.

Run without arguments for the checks, or with --bounds followed by calculator
arguments. With --data, print the six JSON datasets. The source files are
included verbatim. Only JSON files use compression. Checks run in a private
temporary directory, removed at exit. No network access is needed.
"""
from base64 import b64decode
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zlib import decompress
import json
import subprocess
import sys

files = {}

files['bounds.py'] = r'''"""Exact lower bounds for the full product of two symmetric matrices.

Run with Python 3.10+. Requires only the standard library.
The optional exponent column assumes the geometric border rank lower bound
from the OpenAI preprint cited in Section 8 of the paper.
"""
from __future__ import annotations

from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt


def D(m):
    return m*(m+1)//2


def prime_power(q):
    if not isinstance(q, int) or q < 2:
        return False
    p = 2
    while p*p <= q and q % p:
        p = 3 if p == 2 else p+2
    if p*p > q:
        return True
    while q % p == 0:
        q //= p
    return q == 1


def sign_of_sum(a, b, x, c, y):
    """Sign of a - b sqrt(x) - c sqrt(y), with b, c, x, y positive."""
    if min(b, c, x, y) <= 0:
        raise ValueError("Both radical terms must be positive.")
    if a <= 0:
        return -1
    t = a*a - b*b*x - c*c*y
    if t <= 0:
        return -1
    v = t*t - 4*b*b*x*c*c*y
    return (v > 0) - (v < 0)


def parts(q, k, ratio, n=None, ell=None):
    """Exact residual as a - b sqrt(x) - c sqrt(y). Use n=None for the limit."""
    if k not in (1, 2) or (k == 2 and q != 2) or not prime_power(q):
        raise ValueError("Use a prime power and k=1, or q=2 and k=2.")
    if not isinstance(ratio, (int, F)) or not 0 <= ratio <= 2:
        raise ValueError("Use an exact rational trial ratio from 0 to 2.")
    if n is None:
        if ell is not None:
            raise ValueError("The limiting test takes no sample length.")
        inv, eps, base = F(0), F(0), F(1, 2)
    else:
        if not (n >= 2 and 2 <= ell <= n and ell % 2 == 0):
            raise ValueError("Use even ell between 2 and n.")
        inv, eps, base = F(1, n), F(1, q**ell), F(D(n-ell), n*n)
    R = F(ratio)
    Q = q**k
    p = F(q-1, q)
    c = p/F(Q-1, Q)
    mu = R/q
    nu = R/Q

    def variance(m):
        return R*inv*F(m-1, m*m) + R**2*F(m-1, m)**2*eps

    error = (c*variance(Q)/(1+2*nu) + F(9,8)*variance(q)
             + (F(3,5)+inv)*R*p*eps + (mu+F(1,4))*inv)
    x = 1+2*nu+inv
    y = 1-2*mu/3
    a = p*R + c*(1+x) + F(9,8)*(1+y) + error - c - base
    return a, 2*c, x, F(9,4), y


def test(q, k, ratio, n=None, ell=None):
    """A negative sign certifies that the normalized rank exceeds ratio."""
    return sign_of_sum(*parts(q, k, ratio, n, ell))


def certificate(n, q, k, ell):
    """First integer length which the fixed inequality does not exclude."""
    N = n*n
    lo, hi = -1, 2*N
    while hi-lo > 1:
        mid = (lo+hi)//2
        if test(q, k, F(mid, N), n, ell) < 0:
            lo = mid
        else:
            hi = mid
    return hi


def best_sample(n, q=2):
    if n < 2 or not prime_power(q):
        raise ValueError("n >= 2 and a prime power q are required.")
    best = None
    for ell in range(2, n+1, 2):
        for k in ((1, 2) if q == 2 else (1,)):
            b = certificate(n, q, k, ell)
            if best is None or b > best[0]:
                best = (b, k, ell)
        # At a fixed trial R <= 2, the coefficient of q^(-ell) is < 11.
        # Further reduction then saves < 1/N. The base falls by at least 1/N.
        if q**ell > 16*n*n:
            break
    return best


@lru_cache(maxsize=None)
def field_ok(q, k, length):
    """Sufficient condition for a projective family of cyclic blocks."""
    if length == 1:
        return True
    lines = (q**k-1)//(q-1)
    subfields = sum(q**j for j in range(1, length//2+1) if length % j == 0)
    return lines * subfields < q**length


def krylov(n, q, k, lengths):
    """Bound for a specified nonincreasing partition into Krylov chains."""
    if n < 2 or not prime_power(q) or k < 1:
        raise ValueError("Invalid n, q or k.")
    if (sum(lengths) != n or min(lengths) < 1
            or sorted(lengths, reverse=True) != list(lengths)
            or not any(t >= 2 for t in lengths)
            or not all(field_ok(q, k, t) for t in set(lengths))):
        raise ValueError("The chain lengths must satisfy the sufficient conditions.")
    lines = (q**k-1)//(q-1)
    degree = sum(D(t-1) for t in lengths)
    kernel = sum(j*t - t//2 for j, t in enumerate(lengths, 1))
    slice_rank = D(n)-kernel
    return max(0, n*n-lines*degree) + (lines*slice_rank + q**(k-1)-1)//q**(k-1)


def balanced_krylov(n, q):
    """Best certificate among equal or nearly equal chains in a short search."""
    if n < 2 or not prime_power(q):
        raise ValueError("n >= 2 and a prime power q are required.")
    best = (0, 0, 0)
    k = 1
    while q**(k-1) <= n:
        for t in range(2, min(n, 2*int_cuberoot(n)+8)+1):
            m = (n+t-1)//t
            a, count = divmod(n, m)
            if not field_ok(q, k, a) or (count and not field_ok(q, k, a+1)):
                continue
            # Closed sums for count blocks of length a+1, then m-count of length a.
            lines = (q**k-1)//(q-1)
            degree = m*D(a-1)+a*count
            kernel = (a*D(m)+D(count)
                      - count*((a+1)//2) - (m-count)*(a//2))
            value = max(0, n*n-lines*degree) + (lines*(D(n)-kernel)+q**(k-1)-1)//q**(k-1)
            if value > best[0]:
                best = (value, k, m)
        k += 1
    return best


def int_cuberoot(n):
    lo, hi = 0, 1 << ((n.bit_length()+2)//3)
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def transfer(n):
    """Conditional ceil((n^(9/4)+2n-1)/3), including the smaller third term."""
    if n < 2:
        raise ValueError("n >= 2 is required.")
    lo, hi = 0, n**3
    while hi-lo > 1:
        mid = (hi+lo)//2
        if 3*mid < 2*n-1 or (3*mid-2*n+1)**4 < n**9:
            lo = mid
        else:
            hi = mid
    return hi


def balance(n, q, ell):
    """Minimum size guaranteed for each part of the common basis in Appendix B."""
    if not (n >= 2 and prime_power(q) and 1 <= ell <= n):
        raise ValueError("Use n >= 2, a prime power q and 1 <= ell <= n.")
    d = D(n)
    M, a = d*(q-1), d*(q-2)
    limit = a*a + 4*M + 4*M*(M-1+a)//q**ell
    return max(0, (q*d-isqrt(limit)+2*q-1)//(2*q))


def psi(n, b):
    """Check both sides of the first crossing D(n)-D(n-f) >= b."""
    if not 0 <= 2*b <= D(n):
        raise ValueError("Invalid common-basis split.")
    first = (2*n+2-isqrt((2*n+1)**2-8*b))//2
    return min(max(f*(n-f), b-D(f))-(n-f) for f in (first-1, first)
               if 0 <= f <= n//2)


def common(n, q):
    """Best Appendix B bound and the first maximizing length."""
    if n < 2 or not prime_power(q):
        raise ValueError("Use n >= 2 and a prime power q.")
    d = D(n)
    limit = (d*(q-2))**2 + 4*d*(q-1)
    # Dropping the nonnegative q^(-ell) term gives an upper bound on b.
    cap = max(0, (q*d-isqrt(limit)+2*q-1)//(2*q))
    top = psi(n, cap)
    best = (-1, 0)
    for ell in range(1, n+1):
        base = n*n + D(n-ell)
        if base+top <= best[0]:
            break
        value = base+psi(n, balance(n, q, ell))
        if value > best[0]:
            best = (value, ell)
    return best


def baseline(n, q):
    """Exact small ranks, then the uniform and binary lower bounds."""
    if n in (2, 3):
        return (5 if n == 2 else 14) + int(q == 2)
    return n*n + D(n) - (0 if q == 2 and n >= 5 else 2)


def row(n, q):
    """Combine the direct bounds. The conditional transfer stays separate."""
    base = baseline(n, q)
    old = common(n, q)
    sample = best_sample(n, q)
    chains = balanced_krylov(n, q)
    lower = max(base, old[0], sample[0], chains[0])
    return n, q, lower, base, *old, *sample, *chains


def main(argv=None):
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('n', nargs='*', type=int, default=[32, 100, 256, 512, 800, 1000, 10000])
    parser.add_argument('--q', nargs='+', type=int, default=[2, 3])
    parser.add_argument('--exponent', action='store_true', help='also display the conditional transfer from Section 8')
    args = parser.parse_args(argv)
    if any(n < 2 for n in args.n) or not all(map(prime_power, args.q)):
        parser.error('Use n >= 2 and prime powers q.')
    header = 'n q lower base common ell_B sample k ell krylov k_chains num_chains'
    print(header + (' conditional' if args.exponent else ''))
    for n in args.n:
        for q in args.q:
            print(*row(n, q),
                  *([transfer(n)] if args.exponent else []))


if __name__ == '__main__':
    main()
'''.encode('utf-8')

files['finite.py'] = r'''"""Exact checks for the binary bound R_2(n) >= n^2 + n(n+1)/2, n >= 5.

Run with Python 3.10 or later using python3 -IB finite.py.
The computations check the arithmetic and finite enumerations in the proof.
"""


def check_finite_binary():
    from collections import Counter
    from fractions import Fraction as F
    from itertools import combinations, combinations_with_replacement, product
    from math import comb, prod

    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions.")

    def dim(n):
        return n * (n + 1) // 2

    def zero_counts(N, eta, polar):
        line = N * (1 + eta) / 2
        plane = N**2 * (1 + 3 * eta + 3 * eta**2 + polar) / 8
        whole = N**3 * (1 + 7 * eta**3) / 8
        return line, plane, whole

    def remainder(N, eta, polar):
        return (7 * N**3 * (eta + F(1, 2)) * (eta - F(1, 4)) *
                (eta - F(1, 4) - F(4, N)) + 7 * N**2 * (eta**2 - polar))

    def parameters():
        # Check the transition at n = 6 and the two large dimensions.
        for n in (5, 6, 7):
            possible = {h for h in range(n) if h * (n - h - 1) <= n - 1}
            assert possible == (set(range(5)) if n == 5 else {0, 1, n - 2, n - 1})
            assert min(s * (n + 1 - s) for s in range(2, n)) == 2 * (n - 1) > n + 1
            assert 3 * n > 2 * (n + 2)
            if n == 5:
                continue
            M, r = 2 * dim(n) - 13, n * n + dim(n) - 1
            for h in (n - 2, n - 1):
                delta = n - 1 - h * (n - h - 1)
                assert delta == (1 if h == n - 2 else n - 1)
                mean = 1 + F(2**(delta + 1) - 3, 2**h)
                lower = 2 * (dim(n) - dim(n - h) - (n - h + 1) * mean)
                assert lower == (M + 1 - F(6, 2**h) if h == n - 2 else M - 1 + F(12, 2**h))
                assert lower > M - 1
            assert 6 * M > 2 * r
            assert F(2 * ((2**n - 3) * M + r), 2**n) - r >= F(61 * M - 31 * r, 32) >= 1
            assert 2 * (61 * M - 31 * r) == 29 * n * n + 91 * n - 1524

        # Both sides of the factorization have partial degrees at most
        # (3, 3, 1) in (N, eta, polar). This grid determines the polynomials.
        C = (-64, 56, F(-21, 2), F(25, 32))
        B = (0, 56, -14, F(21, 16))
        for N, eta, polar in product((64, 128, 256, 512), map(F, range(4)), (0, 1)):
            line, plane, whole = zero_counts(N, eta, polar)
            full = whole - 7 * plane + 14 * line - 8
            affine = sum((C[j] + B[j] * eta) * N**j for j in range(4))
            assert 8 * full - affine == remainder(N, eta, polar)

        # Exact cubic coefficients in powers of N - 64 for C and B after
        # subtracting the stated lower bounds times 8 (N-1)(N-2)(N-4).
        volume = (-8, 14, -7, 1)
        for coeff, bound, target in (
            (C, F(41, 465), (0, F(41304, 155), F(1675, 186), F(1129, 14880))),
            (B, F(24, 155), (0, F(40808, 155), F(274, 31), F(183, 2480))),
        ):
            diff = [x - 8 * bound * y for x, y in zip(coeff, volume)]
            shifted = tuple(sum(diff[j] * comb(j, i) * 64**(j - i)
                                for j in range(i, 4)) for i in range(4))
            assert shifted == target and all(v > 0 for v in shifted[1:])

        # The lower estimate 41r/465 alone suffices from n = 7.
        def margin(n):
            return F(41 * (n * n + dim(n) - 1), 465) - n + F(3, 4)

        assert margin(7) > 0 and margin(8) > margin(7)
        assert margin(9) - 2 * margin(8) + margin(7) == F(123, 465) > 0
        print("OK binary parameter checks at n = 5, 6, 7 and exact polynomial coefficients")

    def extension_field():
        # Bits give coefficients in the basis 1, theta, theta^2.
        def multiply(x, y):
            result = 0
            while y:
                if y & 1:
                    result ^= x
                x <<= 1
                if x & 8:
                    x ^= 0b1011  # theta^3 + theta + 1
                y >>= 1
            return result

        K, nonzero = range(8), range(1, 8)
        m = [[multiply(x, y) for y in K] for x in K]
        assert all(set(m[x]) == set(K) for x in nonzero)
        sq = [m[x][x] for x in K]
        assert set(sq) == set(K)
        trace = [x ^ sq[x] ^ sq[sq[x]] for x in K]

        def gram(basis):
            return [[trace[m[x][y]] for x in basis] for y in basis]

        assert gram((1, 2, 4)) == [[1, 0, 0], [0, 0, 1], [0, 1, 0]]
        assert gram((3, 5, 7)) == [[1, 0, 0], [0, 1, 0], [0, 0, 1]]

        # Appendix A. Each nonzero element lies in three translated triples.
        inv = {x: m[x].index(1) for x in nonzero}
        triple = {inv[x] for x in (2, sq[2], sq[sq[2]])}
        assert len(triple) == 3 and triple | {1} == {x for x in K if trace[x]}
        visits = Counter()
        for b in nonzero:
            values = [m[inv[b]][x] for x in triple]
            a, c, d = values
            assert inv[a] ^ inv[c] ^ inv[d] == 0
            assert all(trace[m[b][x]] == 1 for x in values)
            assert sum(trace[m[b][x]] for x in nonzero) == 4
            visits.update(values)
        assert visits == {x: 3 for x in nonzero}
        assert 11 * 22 < 3 * 7 * 12 <= 11 * 23
        print("OK F_8 trace pairing and seven triples, giving t >= 23 in Appendix A")

        # A bit is set for every binary functional nonzero on x. The union
        # over a tuple determines the binary span of its coordinates.
        mask = [sum(1 << (u - 1) for u in nonzero if (x & u).bit_count() % 2) for x in K]
        types = ("R0", "H1", "A1", "R1", "H2", "A2", "R2", "H3", "A3")
        counts = [0] * 128
        zeros = [[0] * len(types) for _ in counts]
        for a, b, c, d, e, f in product(K, repeat=6):
            span = mask[a] | mask[b] | mask[c] | mask[d] | mask[e] | mask[f]
            counts[span] += 1
            # H is a sum of products on disjoint pairs. A uses an anisotropic
            # first pair. R adds the square of a radical coordinate to H.
            h1 = m[a][b]
            a1 = h1 ^ sq[a] ^ sq[b]
            h2, a2 = h1 ^ m[c][d], a1 ^ m[c][d]
            values = (sq[a], h1, a1, h1 ^ sq[c], h2, a2, h2 ^ sq[e],
                      h2 ^ m[e][f], a2 ^ m[e][f])
            row = zeros[span]
            for i, value in enumerate(values):
                row[i] += value == 0

        N = 64
        volume = (N - 1) * (N - 2) * (N - 4)
        assert counts[127] == volume == 234360
        assert sum(counts) == N**3
        assert all(counts[mask[x]] == N - 1 for x in nonzero)
        assert sum(bool(v) for v in counts) == 16  # zero, 7 lines, 7 planes, full
        for i, name in enumerate(types):
            t = int(name[1])
            eta = F({"H": 1, "A": -1, "R": 0}[name[0]], 2**t)
            polar = F(1, 4**t)
            line, plane, whole = zero_counts(N, eta, polar)
            assert all(zeros[0][i] + zeros[mask[x]][i] == line for x in nonzero)
            for bit in range(7):
                assert sum(row[i] for s, row in enumerate(zeros) if not s & (1 << bit)) == plane
            assert sum(row[i] for row in zeros) == whole
            full = zeros[127][i]
            assert full == whole - 7 * plane + 14 * line - 8
            gap = F(full, volume) - F(41, 465) - F(24, 155) * eta
            assert 8 * volume * gap == remainder(N, eta, polar) >= 0
            if name == "H1":
                extra = gap
                assert extra == F(64, 1395)

        r = 6**2 + dim(6) - 1
        lower = F(41 * r, 465) + F(24, 155)
        upper = 5 + 2 * F(prod(N // 2 - i for i in (1, 2, 4)), volume)
        assert lower == F(2368, 465) > 5
        assert lower + 5 * extra == F(7424, 1395) > upper == F(47, 9)
        assert lower + 5 * extra - upper == F(139, 1395)
        print(f"OK all {N**3} points of F_8^6, {volume} spanning, nine types, gap 139/1395")

    def symmetric_ranks(h):
        # Encode a symmetric matrix by its upper triangle in row order.
        pairs = list(combinations_with_replacement(range(h), 2))
        for word in range(1 << len(pairs)):
            columns = [0] * h
            for bit, (i, j) in enumerate(pairs):
                if word & (1 << bit):
                    columns[i] |= 1 << j
                    columns[j] |= 1 << i
            image = {0}
            for v in columns:
                image.update({v ^ x for x in image})
            yield len(image).bit_length() - 1

    def walsh(values):
        out = list(values)
        step = 1
        while step < len(out):
            for i in range(len(out)):
                if not i & step:
                    a, b = out[i], out[i + step]
                    out[i], out[i + step] = a + b, a - b
            step *= 2
        return out

    def veronese(h):
        # The bit at position j is the j-th monomial in upper triangle order.
        pairs = list(combinations_with_replacement(range(h), 2))
        return [sum(1 << k for k, (i, j) in enumerate(pairs) if (x >> i) & (x >> j) & 1)
                for x in range(1 << h)]

    def slice_weights():
        ranks = list(symmetric_ranks(2))
        assert Counter(ranks) == {0: 1, 1: 3, 2: 4}
        assert sum(15 - dim(5 - s) for s in ranks) == 51
        assert 4 * 12 < 51 <= 4 * 13
        assert 13 - (dim(2) + 4) == 6 and 2**5 * (1 + 8) > 2**8

        for h, coeff in ((3, (12, -3, 2, -5)), (4, (14, -2, 1, -2, 11))):
            for k in range(h + 1):
                # K_j counts j-dimensional subspaces of a k-dimensional kernel.
                K = [prod(F(2**k - 2**i, 2**j - 2**i) for i in range(j))
                     for j in range(h + 1)]
                g = 15 - dim(5 - h + k)
                assert sum(a * b for a, b in zip(coeff, K)) == g
                if h == 4:
                    assert 1 - 2 * K[2] + 12 * K[3] - 110 * K[4] == (-1)**g

            weights = [15 - dim(5 - s) for s in symmetric_ranks(h)]
            G = walsh(weights)
            E = walsh([(-1)**g for g in weights])
            # Independently recover the transforms by counting subspaces
            # on which the associated quadratic vanishes.
            xx = veronese(h)
            points = range(1, 1 << h)
            for v, (g, sign) in enumerate(zip(G, E)):
                z = {x for x in points if not (v & xx[x]).bit_count() % 2}
                a = len(z)
                b = sum(y < (x ^ y) and (x ^ y) in z for x, y in combinations(sorted(z), 2))
                if h == 3:
                    assert g == 768 * (v == 0) - 24 * b + 4 * a - 5
                    assert not v or (b <= 2 and (b < 2 or a == 5))
                else:
                    c = sum(all((u & x).bit_count() % 2 or x in z for x in points) for u in points)
                    assert g == 14336 * (v == 0) - 128 * c + 8 * b - 4 * a + 11
                    assert sign == 1024 * (v == 0) - 16 * b + 24 * a - 110
                    if v and c:
                        assert (a, b, c) in {(7, 7, 1), (11, 13, 2)}
                    if not c:
                        assert a % 2 and 6 * b >= a * (a - 5) and 3 * a - 2 * b <= 15
            if h == 3:
                assert G[0] == 623 and min(G[1:]) == -33
                assert 2 * (G[0] + min(G[1:])) > 18 * 64
            else:
                assert (G[0], E[0]) == (12647, 714)
                assert min(G[1:]) == -185 and max(E[1:]) == 10
                assert min(2 * g - e for g, e in zip(G[1:], E[1:])) == -316
                for d in (1, 2, 4, 8, 16):
                    outside = 2 * (G[0] - 185 * (d - 1)) + 1024 - 10 * d
                    inside = 2 * G[0] - E[0] - 316 * (d - 1) + 1024
                    assert min(outside, inside) > 20 * 1024
        print("OK Appendix A rank counts, ball bound and Walsh transforms for h = 3, 4")

    def points_and_lines():
        points = range(1, 32)
        lines = [(1 << x) | (1 << y) | (1 << (x ^ y))
                 for x, y in combinations(points, 2) if y < (x ^ y)]
        assert len(lines) == len(set(lines)) == 155
        linear = [sum(1 << x for x in points if (u & x).bit_count() % 2) for u in points]
        squares = set(linear)
        products = {a & b for a, b in combinations(linear, 2)}
        assert len(squares) == 31 and len(products) == 465
        xx = veronese(5)
        polar = {x: [xx[x] ^ xx[1 << j] ^ xx[x ^ (1 << j)] for j in range(5)] for x in points}
        seen = set()
        for q in range(1, 1 << dim(5)):
            support = sum(1 << x for x in points if (q & xx[x]).bit_count() % 2)
            seen.add(support)
            a = support.bit_count()
            z = 31 - a
            rad = [x for x in points if not any((q & v).bit_count() % 2 for v in polar[x])]
            r0 = sum(not support & (1 << x) for x in rad)
            count = sum(not support & line for line in lines)
            assert rad and not a % 2 and (a == 16 or r0 == len(rad))
            assert 6 * count == z * (z - 9) + 8 * r0
            assert 6 * count - 330 + 15 * a == (a - 16) * (a - 22) + 8 * r0 >= 0
            if support in squares or support in products:
                assert (a, count) == ((16, 35) if support in squares else (8, 63))
                assert 2 * count - 110 + 5 * a >= 40
        assert len(seen) == 32767 and squares | products <= seen
        assert 5 * 20 > 2 * 35
        r = 39
        lower = F(2 * (55 * r - 4 * len(lines)), 5)
        upper = 31 * r - min(30 * 21, 29 * 21 + 9)
        assert lower == 610 > 591 == upper
        print("OK all 32767 nonzero binary quadratics and 155 lines at n = 5, W >= 610 and W <= 591")

    parameters()
    extension_field()
    slice_weights()
    points_and_lines()


if __name__ == "__main__":
    check_finite_binary()
'''.encode('utf-8')

files['schemes.py'] = r'''"""Verify formulas for the full product of two symmetric matrices.

Run python3 -IB schemes.py. An optional directory argument checks the nine
source files in an existing Machina Visualis data/live-catalog/schemes tree.

Both inputs use the upper triangle in row order, including the diagonal.
Outputs use row order on all n^2 entries. Sparse positions, retained rows
and source term indices start at zero. Signed circuit wires start at one.
"""

import argparse
import json
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from math import gcd, lcm
from pathlib import Path


DATA = Path(__file__).resolve().parent / "data"

# Each (order, length) specifies the total additions, nontrivial scalings
# and common denominator of the expanded circuit terms.
CIRCUITS = {
    (2, 5): (14, 1, 2),
    (3, 14): (53, 3, 2),
    (3, 15): (48, 0, 1),
    (5, 56): (259, 9, 4),
    (5, 63): (260, 0, 1),
}
# Common denominators of the projected terms.
PROJECTIONS = {
    (4, 32): 4, (4, 33): 1, (6, 101): 1, (7, 151): 3, (7, 152): 1,
    (8, 220): 3, (8, 231): 1, (9, 319): 1, (10, 428): 1,
}


def pair(i, j):
    return (i, j) if i <= j else (j, i)


def sparse_term(u, v, w):
    """Write u tensor v tensor w as [denominator, U, V, W] over the integers."""
    denominator = 1
    vectors = []
    for row in (u, v, w):
        scale = lcm(*(x.denominator for x in row))
        denominator *= scale
        vectors.append([[i, int(scale * x)] for i, x in enumerate(row) if x])
    for row in vectors:
        factor = gcd(denominator, *(x for i, x in row))
        denominator //= factor
        for item in row:
            item[1] //= factor
    return [denominator, *vectors]


def linear_map(table, inputs, outputs, denominator):
    """Expand each gate as a linear combination of the original inputs."""
    assert table["inputs"] == inputs and len(table["outputs"]) == outputs
    wires = [[int(i == j) for j in range(inputs)] for i in range(inputs)]

    def read(index):
        assert type(index) is int and 1 <= abs(index) <= len(wires)
        row = wires[abs(index) - 1]
        return row if index > 0 else [-x for x in row]

    for op, i, j in table["gates"]:
        if op == "A":
            row = [x + y for x, y in zip(read(i), read(j))]
        else:
            assert op == "S" and type(j) in (str, int)
            scalar = Fraction(j)
            assert abs(scalar) not in (0, 1) and denominator % scalar.denominator == 0
            row = [scalar * x for x in read(i)]
        wires.append(row)
    return [read(i) for i in table["outputs"]]


def circuit_terms(n, length):
    path = DATA / f"ss{n}-{length}.json"
    record = json.loads(path.read_bytes())
    assert record["original"] == path.name and (record["n"], record["M"]) == (n, length)
    additions, scalings, denominator = CIRCUITS[n, length]
    counts = Counter(op for axis in "UVW" for op, i, j in record[axis]["gates"])
    assert counts == Counter(A=additions, S=scalings)
    assert (record["A"], record["S"]) == (additions, scalings)
    d = n * (n + 1) // 2
    u = linear_map(record["U"], d, length, denominator)
    v = linear_map(record["V"], d, length, denominator)
    w = linear_map(record["W"], length, n * n, denominator)
    # Product k contributes through column k of the output map.
    return [sparse_term(*term) for term in zip(u, v, zip(*w), strict=True)]


def check_tensor(n, length, terms, scale):
    """Expand all terms, then subtract the schoolbook product coefficientwise."""
    d = n * (n + 1) // 2
    assert len(terms) == length
    assert lcm(*(term[0] for term in terms)) == scale
    delta = [0] * (d * d * n * n)
    for denominator, u, v, w in terms:
        assert type(denominator) is int and denominator > 0
        for vector, size in ((u, d), (v, d), (w, n * n)):
            assert vector and len({i for i, x in vector}) == len(vector)
            assert all(type(i) is int and 0 <= i < size and type(x) is int and x
                       for i, x in vector)
            # Each factor stays nonzero after every admissible prime reduction.
            assert gcd(*(x for i, x in vector)) == 1
        for a, x in u:
            for b, y in v:
                offset = (a * d + b) * n * n
                weight = x * y * (scale // denominator)
                for c, z in w:
                    delta[offset + c] += weight * z

    slots = {p: k for k, p in enumerate(combinations_with_replacement(range(n), 2))}
    for i, j, k in product(range(n), repeat=3):
        a, b = slots[pair(i, k)], slots[pair(k, j)]
        delta[(a * d + b) * n * n + i * n + j] -= scale
    assert not any(delta), (n, length, next(i for i, x in enumerate(delta) if x))
    return len(delta)


def check_source(directory, record):
    """Reconstruct a principal restriction from a hash-checked catalogue file."""
    name = record["original"]
    assert Path(name).name == name
    raw = (directory / name).read_bytes()
    assert sha256(raw).hexdigest() == record["sha256"], name
    lines = raw.decode("utf-8").splitlines()
    n = int(next(line.removeprefix("shape=ss") for line in lines if line.startswith("shape=ss")))
    rows = record["indices"]
    pairs = list(combinations_with_replacement(range(n), 2))
    inputs = [pairs.index(p) for p in combinations_with_replacement(rows, 2)]
    outputs = [i * n + j for i in rows for j in rows]
    projected, retained, fractional = [], [], []
    symbols = {"+": 1, "-": -1, "0": 0}
    terms = [line for line in lines if line[:1].isdigit()]
    assert len(terms) == record["source_length"]
    for k, line in enumerate(terms):
        position, text = line.split(":", 1)
        assert int(position) == k
        if "|" in text:
            u, v, w = ([Fraction(c) for c in part.split(",")] for part in text.split("|"))
        else:
            u, v, w = ([symbols[c] for c in part] for part in text.split())
        assert len(u) == len(v) == len(pairs) and len(w) == n * n
        if name == "ss7_r152_q.scheme.txt" and any(x.denominator > 1 for x in u + v + w):
            fractional.append(k)
            assert all(x % 3 == 0 for x in u) and all(x.denominator == 1 for x in v)
            assert all((3 * x).denominator == 1 for x in w)
        term = sparse_term([u[i] for i in inputs], [v[i] for i in inputs],
                           [w[i] for i in outputs])
        if all(term[1:]):
            retained.append(k)
            projected.append(term)
    assert retained == record["term_indices"] and projected == record["terms"], name
    if name == "ss7_r152_q.scheme.txt":
        assert fractional == [129, 141]


def check_formulas(directory=None):
    coefficients = 0
    for (n, length), (_, _, denominator) in CIRCUITS.items():
        coefficients += check_tensor(n, length, circuit_terms(n, length), denominator)
    records = json.loads((DATA / "projections.json").read_bytes())
    assert sorted((r["n"], r["length"]) for r in records) == sorted(PROJECTIONS)
    for record in records:
        n, length, terms = record["n"], record["length"], record["terms"]
        rows = [1, 2, 3, 4] if (n, length) == (4, 33) else list(range(n))
        assert record["indices"] == rows
        source_length = {(4, 32): 56, (4, 33): 63}.get((n, length), length)
        ids = record["term_indices"]
        assert record["source_length"] == source_length and len(ids) == length
        assert ids == sorted(set(ids)) and 0 <= ids[0] <= ids[-1] < source_length
        if (n, length) == (7, 152):
            assert max(abs(x) for t in terms for vector in t[1:] for i, x in vector) == 4
        coefficients += check_tensor(n, length, terms, PROJECTIONS[n, length])
        if directory is not None:
            check_source(directory, record)
    assert coefficients == 740255 and len(CIRCUITS) + len(records) == 14
    return coefficients


def check_graph(n, edges, chosen):
    """Expand the graph formula over Z while counting the actual operations."""
    h = [[(i, i)] for i in range(n)]
    additions = products = 0
    for i, j in chosen:
        h[i].append((i, j))
        h[j].append((i, j))
        additions += 2
    # An output is a signed sum of monomials indexed by two input positions.
    output = {}
    for i, k in product(range(n), repeat=2):
        output[i, k] = Counter((a, pair(i, k)) for a in h[i])
        products += 1
    for i, j in edges:
        a = (i, j)
        if a in chosen:
            for k in range(n):
                # Multiply one difference, then use opposite signs in the two rows.
                products += 1
                additions += 1
                for row, sign in ((i, 1), (j, -1)):
                    output[row, k][a, pair(j, k)] += sign
                    output[row, k][a, pair(i, k)] -= sign
                    additions += 1
        else:
            cache = set()
            for k in range(n):
                for row, other in ((i, j), (j, i)):
                    monomial = a, pair(other, k)
                    if monomial not in cache:
                        cache.add(monomial)
                        products += 1
                    output[row, k][monomial] += 1
                    additions += 1
    assert products == n**3 - len(edges) - (n - 1) * len(chosen)
    assert additions == n**2 * (n - 1) + (n + 2) * len(chosen)
    for i, k in output:
        expected = Counter((pair(i, j), pair(j, k)) for j in range(n))
        assert output[i, k] == expected, (n, chosen, i, k)


def check_family():
    total = 0
    for n in range(2, 11):
        edges = list(combinations(range(n), 2))
        for size in range(len(edges) + 1):
            # All graphs through order five, then one prefix of each size.
            samples = combinations(edges, size) if n <= 5 else [edges[:size]]
            for chosen in samples:
                check_graph(n, edges, set(chosen))
                total += 1
    assert total == 1248
    return total


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions by running Python without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogue", type=Path, nargs="?", help="local source directory")
    args = parser.parse_args()
    coefficients = check_formulas(args.catalogue)
    graphs = check_family()
    extra = " Verified 9 catalogue sources." if args.catalogue is not None else ""
    print(f"Verified 14 formulas ({coefficients} coefficients), 5 circuit costs "
          f"and {graphs} graph identities with costs.{extra}")


if __name__ == "__main__":
    main()
'''.encode('utf-8')

files['verify.py'] = r'''"""Reproduce the numerical statements in the integrated SSn paper.

Run with python3 -IB verify.py. Uses only Python's standard library.
The checks of small examples are regression tests, not proofs in all orders.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import isqrt
import re
import sys

# Begin file adapter
from pathlib import Path
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
bnd = runpy.run_path(str(HERE/'bounds.py'))


def inputs():
    out = subprocess.check_output([sys.executable,'-IB',str(HERE/'bounds.py'),'--exponent'],
                                  text=True, cwd=HERE, timeout=5)
    assert out == (HERE/'sample.txt').read_text(encoding="utf-8")
    return out, (HERE/'paper.tex').read_text(encoding="utf-8")
# End file adapter

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def tri(j):
    return j*(j+1)//2


def bracket(x):
    den = 1 << 144
    a = isqrt(x.numerator*den**2 // x.denominator)
    assert a*a*x.denominator <= x.numerator*den**2 < (a+1)**2*x.denominator
    return F(a, den), F(a+1, den)


def interval_check(q, k, ratio, n=None, ell=None):
    """Independent evaluation with outward square-root intervals."""
    Q = q**k
    c = F(q**(k-1)*(q-1), Q-1)
    z = ratio/q
    zstar = ratio/Q
    lower_chi, upper_chi = bracket(1+2*zstar+(F(1,n) if n else 0))
    left_u, right_u = bracket(1-2*z/3)
    G = c*(ratio-zstar-1)
    if n is None:
        G -= F(1,2)
    else:
        def moment(m):
            return ((m-1)*ratio/n + ((m-1)*ratio)**2/q**ell)/m**2
        G += c*moment(Q)/(1+2*zstar)
        G += F(9,8)*moment(q)
        G += (F(3,5)+F(1,n))*(ratio-z)/q**ell
        G += (z+F(1,4))/n
        G -= F(tri(n-ell), n*n)
    lo = G + c*(lower_chi-1)**2 + F(9,8)*(1-right_u)**2
    hi = G + c*(upper_chi-1)**2 + F(9,8)*(1-left_u)**2
    assert hi < 0 or lo > 0, (q,k,ratio,n,ell,lo,hi)
    sign = 1 if lo > 0 else -1
    assert sign == bnd['test'](q,k,ratio,n,ell)
    return sign


def common_binary(n):
    # Direct minimization in the binary version of Appendix B.
    d = tri(n)
    def psi(b):
        return min(max(i*(n-i), b-tri(i))-(n-i) for i in range(n//2+1))
    top = psi((d-isqrt(d)+1)//2)
    best = 0
    for ell in range(1, n+1):
        base = n*n+tri(n-ell)
        if base+top <= best:
            break
        b = (d-isqrt(d+(d*(d-1) >> ell))+1)//2
        best = max(best, base+psi(b))
    return best


def test_common():
    """Exhaustive integer comparison, independent of both search shortcuts."""
    count = 0
    for n in range(2, 71):
        d = tri(n)
        for q in (2,3,4,5,7,8,9,11,16,25):
            M, a = d*(q-1), d*(q-2)
            values = []
            for ell in range(1, n+1):
                den = q**ell
                num = (a*a+4*M)*den + 4*M*(M-1+a)
                b = bnd['balance'](n,q,ell)
                assert 0 <= 2*b <= d
                # Check that b is the first nonnegative integer >= (qd-sqrt(B))/(2q).
                assert (q*(d-2*b))**2*den <= num
                if b:
                    assert (q*(d-2*b+2))**2*den > num
                loss = min(max((f-1)*(n-f), b-n-f*(f-1)//2)
                           for f in range(n//2+1))
                assert loss == bnd['psi'](n,b)
                values.append(n*n + tri(n-ell) + loss)
                count += 1
            best = max(values)
            assert bnd['common'](n,q) == (best, values.index(best)+1)
    assert count == 24840
    print("OK Appendix B, all splits and lengths for", count, "parameter triples")


def test_small(tex):
    """Match all 36 small entries to the lower bounds and witness lengths."""
    def interval(lo,hi):
        assert lo <= hi
        return str(lo) if lo == hi else f"{lo}–{hi}"

    rows = [s.strip()[:-2].replace(r'\text{--}', '–').split('&') for s in tex.splitlines()
            if re.fullmatch(r'\s*\d+&[0-9&\\{}a-z-]+\\\\',s)]
    assert len(rows) == 9
    schemes = runpy.run_path(str(HERE/'schemes.py'))
    witnesses = dict(schemes['PROJECTIONS'])
    witnesses.update({key:data[2] for key,data in schemes['CIRCUITS'].items()})
    for n,vals in enumerate(rows,2):
        binary = bnd['row'](n,2)[2]
        three = bnd['row'](n,3)[2]
        rational = [None,None,5,14][n] if n<4 else n*n+tri(n)-2
        sq = n*(n+1)*(2*n+1)//6
        # The integral order-two upper bound is the all-edges graph.
        integral = min([length for (m,length),den in witnesses.items()
                        if n == m and den == 1] + [n*tri(n)])
        odd_den = min([length for (m,length),den in witnesses.items()
                       if n == m and den % 2] + [integral])
        dyadic = (min(length for (m,length),den in witnesses.items()
                      if n == m and den & (den-1) == 0)
                  if n <= 5 else sq+(n-1)**2//4-3)
        assert vals == [str(n), interval(binary,odd_den), interval(binary,integral),
                        interval(three,dyadic),interval(rational,sq)], (n,vals)
    print("OK small orders 2 through 10, all 36 intervals or exact entries")


def test_references(tex):
    labels = re.findall(r'\\label\{([^}]+)\}',tex)
    refs = set(re.findall(r'\\(?:eq)?ref\{([^}]+)\}',tex))
    assert len(labels) == len(set(labels)) and refs <= set(labels)
    bib = re.findall(r'\\bibitem\{([^}]+)\}',tex)
    cites = {item.strip() for group in re.findall(r'\\cite(?:\[[^\]]*\])?\{([^}]+)\}',tex)
             for item in group.split(',')}
    assert len(bib) == len(set(bib)) == 6 and cites == set(bib)
    assert '??' not in tex
    print("OK manuscript references,",len(labels),"labels and",len(bib),"cited works")


def test_table():
    out, tex = inputs()
    test_references(tex)
    test_small(tex)
    rows, prior = {}, {}
    for line in out.splitlines()[1:]:
        n,q,best,base,old,ell_B,lower,k,ell,krylov,dim,m,ext = map(int,line.split())
        prior[n,q] = old,ell_B
        assert best == max(base,old,lower,krylov)
        assert (n,q) not in rows
        assert interval_check(q,k,F(lower-1,n*n),n,ell) == -1
        assert interval_check(q,k,F(lower,n*n),n,ell) == 1
        a,r = divmod(n,m)
        part = [a+1]*r+[a]*(m-r)
        assert bnd['krylov'](n,q,dim,part) == krylov
        num = 3*ext-2*n+1
        assert (num-3)**4 < n**9 <= num**4
        rows[n,q] = (lower, krylov, ext, k, ell, dim, m)
    assert len(rows) == 14
    body = tex.split(r'\begin{tabular}',1)[1].split(r'\end{tabular}',1)[0]
    table = []
    for line in body.splitlines():
        if line.strip()[:1].isdigit():
            cells = line.replace(r'\,','').strip(' \\').split('&')
            n,old,binary,ternary,krylov,ext = map(int,cells)
            assert old == common_binary(n) == prior[n,2][0]
            assert (binary,krylov,ext) == rows[n,2][:3]
            assert ternary == rows[n,3][0]
            table.append(n)
    assert table == sorted(n for n,q in rows if q==2)
    assert ','.join(str(prior[n,2][1]) for n in table) in tex
    for n,old,new in [(24,877,872),(25,954,951),(26,1035,1034)]:
        row = bnd['row'](n,2)
        assert row[2] == old and row[4:7] == (old,2,new)
    assert '$877,954,1035$' in tex and '$872,951,1034$' in tex
    for q in (2,3):
        pairs = '&'.join('(%s,%s)'%rows[n,q][3:5] for n in table)
        assert pairs in tex
    pairs = ','.join('(%s,%s)'%rows[n,2][5:] for n in table)
    assert pairs in tex.replace('\n','')
    for q,k,x in [(2,2,18236),(3,1,18097),(4,1,17748),(5,1,17393)]:
        assert interval_check(q,k,F(x,10000)) < 0
        assert interval_check(q,k,F(x+1,10000)) > 0
    assert bnd['sign_of_sum'](F(7),F(2),F(4),F(1),F(9)) == 0
    assert bnd['sign_of_sum'](F(-7),F(2),F(4),F(1),F(9)) == -1
    for n in (4,8,16,24,32,55):
        for q in (2,3,4,5,8,9):
            opt = bnd['best_sample'](n,q)[0]
            for k in ([1,2] if q==2 else [1]):
                for ell in range(2,n+1,2):
                    assert interval_check(q,k,F(opt,n*n),n,ell) > 0
    for q in (1,6,10,12,15,21):
        assert not bnd['prime_power'](q)
    print("OK table, parameters, 14 sampling brackets, 4 limiting brackets and exact radicals")


def test_identities():
    # Clear all denominators by 24 or 64 n² before testing.
    count = 0
    for n in range(2,101):
        G2 = lambda j2: (4*n+2)*j2-j2*j2   # 8 G(j2/2)
        for x in range(n):
            # x + 1/2 + x/(2n)
            b2n = 2*n*x+n+x
            assert b2n <= 2*n*n
            assert (24*n*n*b2n-4*b2n*b2n
                    <= n*n*(24*n+48*n*x-16*x*x+8*x-1))
            assert (16*n**3+8*b2n**2-64*n*(n-1)*tri(x+1)
                    == n*(8*x-4*n+7)**2+15*n+8*x*x)
            for s in range(1,min(n,2*(n-x-1))+1):
                left = 12*n*(2*x+2+s)+3*(G2(2*x+s)-G2(2*s))
                right = 24*n+48*n*x-16*x*x+8*x-1+(3*s-2*x-1)**2
                assert left == right
                count += 1
    for i in range(58,101):
        h = F(i,100)
        for j in range(34,101,3):
            y = F(j,100)
            mu, z = F(3,2)*(1-h*h), F(3,2)*(1-y*y)
            P = lambda t:F(9,8)*(1-t)**2
            assert P(y)-P(h) == F(3,4)*(1-h)/h*(z-mu)+(z-mu)**2/(2*h*(h+y)**2)
    for i,j in product(range(10,26),repeat=2):
        s,t = F(i,10), F(j,10)
        dz = (t*t-s*s)/2
        assert (t-1)**2-(s-1)**2 == (2-2/s)*dz+4*dz*dz/(s*(s+t)**2)
    # A rational lower bound on 1/sqrt(3) suffices for both coefficients.
    h = F(577,1000)
    assert 3*h*h < 1 and F(3,4)*(1-h)/h < F(3,5)
    assert 1/(2*h*(h+F(1,3))**2) < F(9,8)
    print("OK compression identities, half-integral parameters",count,"and both majorants")


def rank_p(columns, p):
    pivots = {}
    for col in columns:
        x = tuple(y%p for y in col)
        while any(x):
            j = next(i for i,v in enumerate(x) if v)
            if j in pivots:
                x = tuple((a-x[j]*b)%p for a,b in zip(x,pivots[j]))
            else:
                inv = pow(x[j],-1,p)
                pivots[j] = tuple(inv*v%p for v in x)
                break
    return len(pivots)


def rank2(columns):
    pivots = {}
    for x in columns:
        while x:
            j = x.bit_length()
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)


def binary_spaces(d):
    # Every echelon basis exactly once. Highest set bit is its pivot.
    for r in range(d+1):
        for piv in combinations(range(d),r):
            free = [(i,j) for i,k in enumerate(piv) for j in range(k) if j not in piv]
            for data in range(1<<len(free)):
                rows = [1<<j for j in piv]
                for h,(i,j) in enumerate(free):
                    rows[i] |= ((data>>h)&1)<<j
                yield tuple(rows)


def bin_mv(A, v, n):
    return sum(((((A>>(i*n))&v).bit_count())&1)<<i for i in range(n))


def bin_trans(A,n):
    return sum(((A>>(i*n+j))&1)<<(j*n+i) for i,j in product(range(n),repeat=2))


def bin_mat(A,B,n):
    # Row i of AB is B^t times row i of A (viewed as a column).
    BT = bin_trans(B, n)
    return sum(bin_mv(BT,(A>>(n*i))&((1<<n)-1),n)<<(n*i) for i in range(n))


def sym_units(n):
    return [(1<<(i*n+j))|(1<<(j*n+i)) for i in range(n) for j in range(i,n)]


def combine(masks,vec):
    out = 0
    for j,x in enumerate(masks):
        if vec>>j&1:
            out ^= x
    return out


@lru_cache(maxsize=None)
def eval4(A,n):
    # F4 = F2[t]/(t^2+t+1). Vector x+t*y is stored as the pair (x,y).
    # All minors have degree <= 3 < 4, so the grid recovers generic rank.
    m = 1<<n
    values = []
    for first in range(n):
        for tail in product(range(4),repeat=n-first-1):
            x = (1<<first)+sum((a&1)<<(first+i+1) for i,a in enumerate(tail))
            y = sum((a>>1)<<(first+i+1) for i,a in enumerate(tail))
            u,v = bin_mv(A,x,n),bin_mv(A,y,n)
            values.append((u+m*v,v+m*(u^v)))
    return values


def generic_dim(space,n):
    if not space:
        return 0
    best = 0
    for pair_list in zip(*(eval4(A,n) for A in space)):
        r = rank2(t for pair in pair_list for t in pair)
        assert r%2 == 0
        best = max(best,r//2)
        if best == min(len(space),n):
            break
    return best


def test_spaces():
    # For H = span(E11, E22, E31+E32), det(Hv) = x*y*(x+y).
    # All binary evaluations miss the maximum over the algebraic closure.
    assert max(rank2((x,2*y,4*(x^y))) for x,y in product(range(2),repeat=2)) == 2
    assert generic_dim((1,1<<4,3<<6),3) == 3
    total_T = total_D = 0
    for n in (2,3):
        units = sym_units(n)
        assert bin_mat(1, (1<<1)|(1<<n), n) == (1<<1)
        assert bin_mat((1<<1)|(1<<n), 1, n) == (1<<n)
        d = len(units)
        images = {B:[bin_mat(A,B,n) for A in units] for B in range(1<<(n*n))}
        for rows in binary_spaces(d):
            T = tuple(combine(units,r) for r in rows)
            a = generic_dim(T,n)
            assert len(T) <= tri(a)
            assert rank2(y for B in T for y in images[B]) >= n*a
            total_T += 1
        # All binary matrix spaces at n=2 and dimensions <= 2 at n=3.
        pairs = [bin_mat(A,B,n) for A in units for B in units]
        columns = [sum(((X&z).bit_count()%2)<<j for j,z in enumerate(pairs))
                   for X in range(1<<(n*n))]
        for D0 in binary_spaces(n*n):
            if n==3 and len(D0)>2:
                break
            a = generic_dim(D0,n)
            b = generic_dim(tuple(bin_trans(x,n) for x in D0),n)
            assert len(D0) <= a*b
            A = rank2((columns[x]>>(d*i))&((1<<d)-1) for x in D0 for i in range(d))
            B = rank2(sum(((columns[x]>>(i*d+j))&1)<<i for i in range(d))
                      for x in D0 for j in range(d))
            assert A >= d-tri(n-b) and B >= d-tri(n-a), (n,D0,a,b,A,B)
            total_D += 1
    assert (total_T,total_D) == (2841,44014)
    print("OK binary input subspaces",total_T,"and output subspaces",total_D)


def partitions(n, high=None):
    if n == 0:
        yield ()
        return
    for i in range(min(n,high or n),0,-1):
        for rest in partitions(n-i,i):
            yield (i,)+rest


def test_chains():
    matrices = passes = 0
    for n in (2,3,4):
        parts = [part for part in partitions(n) if part[0] > 1]
        units = sym_units(n)
        d = len(units)
        pre = [tuple(sum(((bin_mat(A,B,n)>>i)&1)<<j for j,B in enumerate(units))
                     for A in units) for i in range(n*n)]
        # Evaluate each trilinear contraction directly on symmetric matrix units.
        prev = 0
        columns = [0]*d
        for index in range(1<<(n*n)):
            X = index^(index>>1)
            if index:
                i = (X^prev).bit_length()-1
                columns = [a^b for a,b in zip(columns,pre[i])]
            prev = X
            matrices += 1
            r = rank2(columns)
            mask = (1<<n)-1
            rows = [(X>>(i*n))&mask for i in range(n)]
            data = [1]
            for _ in range(n-1):
                data.append(combine(rows,data[-1]))
            chains = [data]+[[1<<i,rows[i]] for i in range(1,n)]
            for part in parts:
                if rank2(a for j,h in enumerate(part) for a in chains[j][:h]) == n:
                    assert d-r <= sum(i*h-h//2 for i,h in enumerate(part,1))
                    passes += 1
    for n,q in ((2,3),(3,3),(2,5)):
        parts = [part for part in partitions(n) if part[0]>1]
        units = sym_units(n)
        d = len(units)
        # Each entry of A B for two symmetric matrix units is zero or one.
        pairs = [[tuple(i for i in range(n*n) if bin_mat(A,B,n)>>i&1)
                  for B in units] for A in units]
        for X in product(range(q),repeat=n*n):
            matrices += 1
            rows = [X[i*n:(i+1)*n] for i in range(n)]
            first = (1,)+(0,)*(n-1)
            chains = [[first, rows[0], tuple(sum(a*b for a,b in zip(rows[0],col))%q
                                             for col in zip(*rows))]]
            chains += [[tuple(int(i==j) for j in range(n))] for i in range(1,n)]
            for part in parts:
                if rank_p([v for j,h in enumerate(part) for v in chains[j][:h]], q) != n:
                    continue
                rank = rank_p([[sum(X[i] for i in positions) for positions in col]
                               for col in pairs],q)
                assert d-rank <= sum(i*h-h//2 for i,h in enumerate(part,1))
                passes += 1
    assert (matrices,passes) == (86453,129220)
    print("OK Krylov slice bounds for", matrices, "matrices with", passes,
          "successful fixed-seed chain tests")


def test_pencil():
    # Order two. Six-term formula over every field with the off-diagonal edge.
    for q,k in ((2,1),(2,2),(3,1),(5,1)):
        N, ell = 4, 2
        Q = q**k
        R = F(6,N)
        U = [(1,1,0)]*2+[(0,1,1)]*2+[(0,1,0)]*2
        V = [(1,0,0),(0,1,0),(0,1,0),(0,0,1),(-1,1,0),(0,-1,1)]
        W = [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(1,0,-1,0),(0,1,0,-1)]
        for i,j in product(range(3),repeat=2):
            A = sym_units(2)[i]
            B = sym_units(2)[j]
            for c in range(N):
                assert sum(a[i]*b[j]*w[c] for a,b,w in zip(U,V,W)) == (bin_mat(A,B,2)>>c&1)
        def add(a,b):
            return tuple((x+y)%q for x,y in zip(a,b))
        law = Counter((s*i*i%q, s*i*j%q, s*j*j%q)
                      for i,j in product(range(q),repeat=2) for s in range(1,q))
        pencil = Counter()
        if k == 1:
            for x,y in product(law,repeat=2):
                pencil[(add(x,y),)] += law[x]*law[y]
        else:
            for x,y,z in product(law,repeat=3):
                pencil[(add(x,y),add(y,z),add(z,x))] += law[x]*law[y]*law[z]
        counts = [Counter() for _ in range(2**k)]
        for matrices,weight in pencil.items():
            support = [frozenset(i for i,a in enumerate(U) if sum(x*y for x,y in zip(A,a))%q)
                       for A in matrices]
            union = frozenset().union(*support)
            def dim(lst, inds):
                return rank_p([lst[i] for i in inds],q)
            for i,S in enumerate(support):
                counts[i][6-len(S)] += weight
                assert len(S) >= dim(W,S)+dim(V,S)-3
            counts[-1][6-len(union)] += weight
            assert sum(dim(W,S) for S in support) >= q**(k-1)*dim(W,union)
            assert sum(map(len,support)) == q**(k-1)*len(union)
        for i,count in enumerate(counts):
            m = Q if i == len(counts)-1 else q
            mean = sum((F(j,N)-R/m)*w for j,w in count.items())/count.total()
            second = sum((F(j,N)-R/m)**2*w for j,w in count.items())/count.total()
            assert 0 <= mean <= R*F(m-1,m)*F(1,q**ell)
            assert second <= R*F(m-1,2*m*m)+R**2*F(m-1,m)**2/q**ell
    print("OK exact sample distributions for order two over F2 (single and pair), F3, F5")


def test_extension():
    # An independent check of the moments over the nonprime field F4.
    # Enumerate Z_2 directly on order-two symmetric matrices.
    # Elements are 0,1,t,t+1, with t^2=t+1. The trace is the t bit.
    mul = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
    field = range(4)
    for x in field:
        assert x ^ mul[x][x] == x>>1
    def dot4(x,u):
        return mul[x[0]][u[0]] ^ mul[x[1]][u[1]] ^ mul[x[2]][u[2]]
    one = Counter(tuple(mul[lam][z] for z in (mul[x][x], mul[x][y], mul[y][y]))
                  for lam in (1,2,3) for x,y in product(field,repeat=2))
    law = Counter()
    for x,y in product(one,repeat=2):
        law[tuple(u^v for u,v in zip(x,y))] += one[x]*one[y]
    forms = list(product(field,repeat=3))[1:]
    for f in forms:
        a = F(sum(m*(-1)**(dot4(x,f)>>1) for x,m in one.items()),one.total())
        b = F(sum(m*(-1)**(dot4(x,f)>>1) for x,m in law.items()),law.total())
        assert abs(a) <= F(1,4) and b == a*a
    # All pairs of nonzero ordered forms, allowing proportional pairs.
    z = {f:[dot4(x,f)==0 for x in law] for f in forms}
    for f,g in product(forms,repeat=2):
        c = Counter()
        for a,b,w in zip(z[f],z[g],law.values()):
            c[a+b] += w
        # r=2 and n=2 permit either one class of size two or two singletons.
        mean = sum((F(j,4)-F(1,8))*v for j,v in c.items())/law.total()
        second = sum((F(j,4)-F(1,8))**2*v for j,v in c.items())/law.total()
        assert 0 <= mean <= F(3,128)
        assert second <= F(3,64) + F(9,1024)
    print("OK F4 order-two character sums for 63 forms and moments for 3969 pairs")


def test_transfer():
    total = 0
    for n in range(2,13):
        got = Counter()
        # The three cyclic rotations are (Z,X,Y), (X,Y,Z), (Y,Z,X).
        for pivot in range(3):
            m = n-(pivot==2)
            offset = n-m
            left, right = {}, {}
            for outer,inner in product(range(m), repeat=2):
                if outer < inner:
                    continue
                for target,strict in ((left,pivot==1),(right,False)):
                    if strict and outer==inner:
                        continue
                    target[outer,inner] = (outer+offset,inner,outer)
                    target[inner,outer] = (outer+offset,inner,outer)
            for a,j,b in product(range(m),repeat=3):
                if (a,j) not in left or (b,j) not in right:
                    continue
                x,y,l = left[a,j]
                z,w,r = right[b,j]
                degree = l-a+r-b
                assert degree >= 0
                if degree:
                    continue
                terms = [(x,y),(w,z),(b+offset,a+offset)]
                start = (pivot-1)%3
                key = tuple(terms[(i-start)%3] for i in range(3))
                got[key] += 1
        exact = Counter(((i,j),(j,k),(k,i)) for i,j,k in product(range(n),repeat=3))
        assert got == exact
        total += len(got)
    assert total == 6083
    print("OK trilinear constant terms for orders 2 through 12,",total,"monomials")


def test_crossover():
    # Compare against the conditional transfer at exactly the threshold needed.
    for n in range(32,1297):
        transfer = bnd['transfer'](n)
        x = transfer if n < 858 else transfer-1
        strict = False
        for ell in range(2,n+1,2):
            if x < 2*n*n:
                for k in (1,2):
                    if bnd['test'](2,k,F(x,n*n),n,ell) < 0:
                        strict = True
                        break
            if strict or 2**ell > 16*n*n:
                break
        assert strict == (n < 858), (n,x,strict)
    assert bnd['best_sample'](858,2)[0] == 1328624
    assert bnd['transfer'](858) == 1328655
    assert 1296 == 6**4
    assert bnd['transfer'](1296) == 3360096 > 2*1296**2
    print("OK binary sampling vs conditional transfer, 32..1296, change at 858")


if __name__ == '__main__':
    test_table()
    test_common()
    test_identities()
    test_spaces()
    test_chains()
    test_pencil()
    test_extension()
    test_transfer()
    test_crossover()
    runpy.run_path(str(HERE/'finite.py'))['check_finite_binary']()
    runpy.run_path(str(HERE/'schemes.py'))['main']()
    print("PASS. Finite tests only. See the paper for the general proofs.")
'''.encode('utf-8')

files['sample.txt'] = r'''n q lower base common ell_B sample k ell krylov k_chains num_chains conditional
32 2 1609 1552 1588 3 1609 1 6 1465 2 6 833
32 3 1651 1550 1564 3 1651 1 4 1388 1 6 833
100 2 17048 15050 16285 5 17048 1 8 15670 3 20 10608
100 3 17311 15048 15987 4 17311 1 6 14639 2 17 10608
256 2 115919 98432 109227 8 115919 2 8 109664 3 32 87552
256 3 116390 98430 106612 5 116390 1 6 100496 2 29 87552
512 2 470240 393472 441194 10 470240 2 10 453314 3 47 416000
512 3 469404 393470 429043 6 469404 1 6 411648 2 40 416000
800 2 1154313 960400 1081626 11 1154313 2 10 1126750 4 80 1135103
800 3 1150179 960398 1050303 6 1150179 1 8 1016832 2 48 1135103
1000 2 1807104 1500500 1692849 12 1807104 2 10 1778410 4 84 1875138
1000 3 1799568 1500498 1642573 6 1799568 1 8 1596523 2 56 1875138
10000 2 189289300 150005000 170501112 18 182160646 2 14 189289300 5 400 333340000
10000 3 180850419 150004998 164889104 8 180850419 1 10 167966635 3 304 333340000
'''.encode('utf-8')

files['paper.tex'] = r'''\documentclass[11pt,a4paper,reqno]{amsart}
\usepackage{lmodern}
\usepackage[margin=26mm,top=26mm,bottom=26mm,headsep=6mm]{geometry}
\usepackage{amsmath,amssymb,amsthm,booktabs,xcolor}
\definecolor{ink}{HTML}{164968}
\usepackage[unicode,colorlinks=true,linkcolor=ink,citecolor=ink,urlcolor=ink,
pdftitle={Lower bounds for multiplying two symmetric matrices over finite fields},
pdfauthor={Andrzej Marszałek},pdfsubject={Bilinear complexity and tensor rank}]{hyperref}
\usepackage{orcidlink}
\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{prop}[theorem]{Proposition}
\newtheorem{cor}[theorem]{Corollary}
\newcommand{\F}{\mathbb F}
\newcommand{\Z}{\mathbb Z}
\newcommand{\Q}{\mathbb Q}
\newcommand{\E}{\mathbb E}
\newcommand{\D}{\mathcal D}
\newcommand{\rk}{\operatorname{rk}}
\newcommand{\Sym}{\operatorname{Sym}}
\newcommand{\im}{\operatorname{im}}
\newcommand{\Span}{\operatorname{span}}
\newcommand{\Tr}{\operatorname{Tr}}
\newcommand{\wt}{\operatorname{wt}}
\newcommand{\rad}{\operatorname{rad}}
\newcommand{\mm}{\mathsf M}
\newcommand{\tr}{\operatorname{tr}}
\newcommand{\doi}[1]{\href{https://doi.org/#1}{\nolinkurl{doi:#1}}}
\newcommand{\pair}[2]{\langle #1,#2\rangle}
\setlength{\emergencystretch}{1.5em}
\raggedbottom
\widowpenalty=10000
\clubpenalty=10000
\begin{document}
\title[Multiplying two symmetric matrices over finite fields]{Lower bounds for multiplying two symmetric\\ matrices over finite fields}
\author[A. Marszałek]{Andrzej Marszałek\texorpdfstring{\,\orcidlink{0009-0006-6148-2965}}{}}
\address{Independent Researcher}
\urladdr{\url{https://github.com/hipotures/machina-mundi}}
\date{Version 1 \enspace\textperiodcentered\enspace 29 December 2026 \enspace\textperiodcentered\enspace \href{https://doi.org/10.5281/zenodo.25769996}{doi:10.5281/zenodo.25769996}}
\subjclass[2020]{15A69, 68Q17, 15A03, 11T24}
\keywords{Tensor rank, symmetric matrix multiplication, bilinear complexity, finite fields, quadratic forms}
\begin{abstract}
Let $R_q(n)$ denote the bilinear rank of the full product of two
independently variable symmetric matrices of order $n$ over $\F_q$.
We prove
$R_q(n)\ge(1+q/(2(q-1)))n^2-O_q(n^{5/3})$
by choosing sparse output functionals whose matrices admit short
Krylov chains. Over $\F_2$ this gives $2n^2-O(n^{5/3})$.
A second argument samples low-rank inputs and gives explicit bounds
at individual sizes. Over $\F_3$ it gives
$\liminf R_3(n)/n^2>1.8097$.
Counting zeros of quadratic forms gives
$R_2(n)\ge n^2+\binom{n+1}{2}$ for every $n\ge5$.
The binary lower bounds also hold over the integers.
We also give a degeneration from three symmetric products to
unrestricted multiplication. Its numerical consequence uses an
external estimate for geometric border rank. The direct bounds above
are independent of that estimate.
\end{abstract}
\maketitle

\section{The full product of two symmetric matrices}
Write $V=K^n$, $S=\Sym_n(K)$, $D(j)=j(j+1)/2$ and $d=D(n)$.
Let $R_K(n)$ be the least length $r$ of a formula
\[
 AB=\sum_{i=1}^{r}a_i(A)b_i(B)C_i,\qquad
 a_i,b_i\in S^*,\quad C_i\in M_n(K),\quad A,B\in S.
\]
We require every entry of $AB$. The tensor has format
$d\times d\times n^2$. The input matrices vary independently, and
the simple tensors in a decomposition need satisfy no symmetry.
Write $R_q(n)=R_{\F_q}(n)$ and $N=n^2$.
The output matrices $C_i$ span $M_n(K)$, since $E_{jj}B$ gives an
arbitrary row in position $j$. Our pairing is $\pair X C=\tr(X^t C)$.
We count products of linear forms, with linear operations free.

For $n\ge2$ the lower bound $n^2+d-2$ holds over every field
\cite[Theorem~1.1]{uniform}. Its leading coefficient is $3/2$.
We ask how much can be gained when the field is fixed and finite.

\begin{theorem}\label{main}
For every fixed prime power $q$,
\[
 R_q(n)\ge\left(1+\frac{q}{2(q-1)}\right)n^2-O_q(n^{5/3}).
\]
In particular $R_2(n)\ge 2n^2-O(n^{5/3})$. In addition,
\[
 \liminf_{n\to\infty}\frac{R_3(n)}{n^2}>1.8097,\qquad
 \liminf_{n\to\infty}\frac{R_4(n)}{n^2}>1.7748.
\]
\end{theorem}

Theorems~\ref{sparse} and~\ref{finite} give explicit bounds with no
unspecified constants. For instance Theorem~\ref{finite} gives
$R_2(100)\ge17\,048$ and $R_3(100)\ge17\,311$. For small binary
orders we use a third argument.

\begin{theorem}\label{binary}
For every $n\ge5$,
\begin{equation}\label{plus}
 R_2(n)\ge n^2+D(n).
\end{equation}
\end{theorem}

An identity over a commutative ring descends to any quotient.
Thus the binary lower bounds hold for formulas over $\Z$ and, more
generally, over every ring with quotient $\F_2$. They still hold if
one or both inputs have opposite signs across the diagonal and free
diagonal entries, since the reductions coincide. This argument gives
no such transfer to $\Q$ or to arbitrary extensions of $\F_2$.

\subsection{Context and proof strategy}
At order two the ranks are six over $\F_2$ and five over every
other field \cite[Theorem~3]{stapleton}. At order three the
corresponding ranks are fifteen and fourteen
\cite[Corollary~1.4(2)]{reed-small}. Reed gives upper bounds in
arbitrary dimension \cite{reed}. For two unrestricted matrix inputs,
Shpilka \cite{shpilka} obtained a lower bound of $3n^2-o(n^2)$
over $\F_2$. We use his sparse polynomial argument on the
\emph{output} of the symmetric product in Section~\ref{krylov}.
Large matrix rank alone is insufficient here. For instance over
$\F_2$, $\pair{I_n}{AB}$ involves only the diagonal variables, even
though $I_n$ is invertible. We use a basis of Krylov chains to
control the kernel of each bilinear form.

Sections~\ref{space} and~\ref{samples} instead start with low-rank
inputs. We bound both the space of output functionals supported
on the vanishing terms and the space of right inputs computed by
those terms. Sections~\ref{deletion}--\ref{eight} develop the deletion
method of \cite{uniform} to prove Theorem~\ref{binary} for $n\ge6$.
Appendix~\ref{five} treats order five. Appendix~\ref{basis} gives a
complementary bound that can be stronger at intermediate sizes.

Let $\mm_n$ denote unrestricted matrix multiplication and let
$\underline R_{\overline K}$ denote geometric border rank, defined
by Zariski closure over an algebraic closure of $K$. In
Section~\ref{border} we prove for every field $K$ and $n\ge2$ that
\begin{equation}\label{transfer}
 \underline R_{\overline K}(\mm_n)\le 2R_K(n)+R_K(n-1)
 \le 3R_K(n)-(2n-1).
\end{equation}
The geometric border rank lower bound reported in \cite{openai}
would therefore imply $R_K(n)\ge(n^{9/4}+2n-1)/3$.
With that input the ratio $R_K(n)/n^2$ diverges.
Our direct arguments give independent
certificates and, in a range of finite sizes, stronger numbers.
Section~\ref{examples} compares the bounds and describes their
verification.

\section{Sparse output functionals}\label{krylov}
Fix $k\ge1$ and a partition $n=l_1+\cdots+l_m$ with
$l_1\ge\cdots\ge l_m\ge1$ and $l_1\ge2$. Put
\[
 M=\frac{q^k-1}{q-1},\quad
 h=\sum_j\binom{l_j}{2},\qquad
 b=d-\sum_{j=1}^m\left(jl_j-\lfloor l_j/2\rfloor\right).
\]
For each length $l\ge2$ used, suppose that
\begin{equation}\label{field}
 M\sum_{\substack{e\mid l\\1\le e<l}}q^e < q^l .
\end{equation}

\begin{theorem}\label{sparse}
With these parameters,
\[
 R_q(n)\ge \max(0,N-Mh)+\left\lceil Mb/q^{k-1}\right\rceil .
\]
\end{theorem}
\begin{proof}
Suppose $X\in M_n(\F_q)$ has vectors $v_1,\ldots,v_m$ such that
\begin{equation}\label{chains}
 (X^t)^i v_j,\qquad 1\le j\le m,\quad 0\le i<l_j,
\end{equation}
form a basis. We first prove $\rk((A,B)\mapsto\pair X{AB})\ge b$.
Its right kernel consists of the symmetric $B$ such that $BX^t$
is alternating, since these are exactly the matrices orthogonal
to all symmetric $A$ under the trace pairing. Alternating includes
vanishing diagonal in characteristic two. In particular
$BX^t=-XB$, so $B$ is determined by the $Bv_j$.

In the subspace of this kernel where $Bv_i=0$ for $i<j$, the whole
of every earlier chain is killed. Thus $Bv_j$ is orthogonal to
all earlier chains. It is also orthogonal to the odd powers in its
own chain. Indeed for $w=(X^t)^a v_j$ we have
\[
 0=w^tBX^t w=(-1)^a v_j^t B(X^t)^{2a+1}v_j .
\]
All these constraints are independent by \eqref{chains}. The possible
$Bv_j$ therefore have dimension at most
$n-\sum_{i<j}l_i-\lfloor l_j/2\rfloor$. Summing the successive
dimensions gives the asserted kernel bound $d-b$.

We next show that fixed seed vectors $v_j$ can work simultaneously
for $X(s)=\sum_{i=1}^k s_i X_i$ for all projective points $[s]$.
For a block of length $l\ge2$, choose a linear map
$\eta:\F_q^k\to\F_{q^l}$ taking every nonzero vector to an element
of degree $l$. A uniform linear map sends any fixed nonzero vector
to a uniform element. All elements of smaller degree lie in proper
subfields. The union bound on the $M$ projective representatives
and \eqref{field} prove existence, since scalar multiples have the
same degree. On this block let $X(s)^t$ be multiplication by
$\eta(s)$ and use the seed $1$. For a singleton block use the zero
operator and the seed $1$. This gives the required example.

Now vary $X_1,\ldots,X_k$ freely, keeping the seeds fixed. The product
of the $M$ determinants in \eqref{chains} has degree at most $Mh$
and is nonzero as a function by the example. Choose $N$ of the
$C_i$ forming a basis and take the pairings with these matrices
as coordinates on each $X_i$. The sparsity argument of \cite[Lemma~3]{shpilka}
gives a point where the product is nonzero with at most
$Mh$ nonzero coordinates across the $k$ matrices. For completeness,
reduce each variable by $x^q=x$. Pick a nonzero monomial and set
all variables outside it to zero. The reduced polynomial remains
nonzero, and is nonzero as a function by univariate interpolation
one variable at a time. The chosen monomial involves at most $Mh$
variables.

Thus at least $\max(0,N-Mh)$ of the chosen positions are zero
simultaneously. Each other position is active at either zero or
$q^{k-1}$ of the projective points, since its pairing with $X(s)$
is linear in $s$. Each point requires at least $b$ active terms by
the slice rank bound. Summation gives the result.
\end{proof}

For the first part of Theorem~\ref{main}, take
$k=\lfloor\log_q(n^{1/3})\rfloor$ for large $n$ and use
$m=\lceil n^{2/3}\rceil$ blocks of lengths differing by at most one.
Condition \eqref{field} holds eventually since the sum there is
$O_q(q^{l/2})$. We have $M=O_q(n^{1/3})$, $h=O(n^{4/3})$ and
$b=n^2/2-O(n^{5/3})$. Also
$M/q^{k-1}=\frac q{q-1}(1-q^{-k})$ with $q^{-k}=O_q(n^{-1/3})$.
Substitution proves the claim. In particular the coefficient over
$\F_2$ is two. This assertion provides no upper bound on the rank.

\section{Two restrictions of the product}\label{space}
We give two inequalities with lengths normalized by $N=n^2$.
All dimensions and ranks of linear maps in their proofs are unchanged
on extending the ground field. We work over an algebraic closure for
generic choices. A finite list of nonvanishing minors, each individually
attainable, can be imposed simultaneously by taking their product.

For $P\le V$ denote by $S_P$ the symmetric matrices with image
in $P$. They have the form $BYB^t$ with $B$ a basis matrix for $P$
and $Y$ symmetric. Extending the columns to a basis proves this
description and $\dim S_P=D(\dim P)$. The alternating analogue
has dimension $\binom{\dim P}{2}$. Put
\[
 G(j)=d-D(n-j)=nj-j(j-1)/2.
\]
We also evaluate this polynomial at real arguments when indicated.

\begin{lemma}\label{ev}
Work over an algebraically closed field. Let $H$ be a space of
matrices and choose $v$ attaining $a=\max_x\dim Hx$. If $X\in H$ kills $v$, then $\im X\subseteq Hv$.
For $H\subseteq S$ we have $\dim H\le D(a)$.
For a general matrix space $H$, writing $b=\max_u\dim H^t u$,
we have $\dim H\le ab$.
\end{lemma}
\begin{proof}
Choose $X_i v$ forming a basis of $Hv$. For any $y$ the wedge
of the $X_i(v+ty)$ and $X(v+ty)$ vanishes identically.
The linear coefficient gives $Xy\in Hv$.
For symmetric $H$, the kernel of evaluation thus has image in
$Hv\cap v^\perp$. If some member is nonalternating we can take
$v$ also satisfying $v^t X'v\ne0$ for such a member $X'$.
This intersection then has dimension $a-1$. Otherwise the kernel
consists of alternating matrices supported on $Hv$. Both cases
bound the kernel dimension by $\binom a2$.

For arbitrary $H\ne0$, choose $a$ vectors $u_i$ inducing a basis
of $(Hv)^*$ by dot product. The matrices $X$ in the evaluation
kernel are determined by the $X^t u_i$, by the first assertion.
Each vector lies in $H^t u_i\cap v^\perp$, of dimension at most $b-1$
because the restriction of $u_i$ to $Hv$ is nonzero.
Thus $\dim H\le a+a(b-1)$. The zero space is immediate.
\end{proof}

\subsection{Restriction of the output}
Let $\D\subset M_n$ have dimension $\Delta$. Suppose $L$ products
compute all $\pair X{AB}$ for $X\in\D$, that is, the map to $\D^*$.
Define $\chi(z)=(\sqrt{1+2z}-1)^2$.
\begin{lemma}\label{output}
For $z=L/N$ one has
\[
 \Delta/N\le\chi\bigl(z+1/(2n)\bigr).
\]
\end{lemma}
\begin{proof}
After transposition and interchange of the inputs we may suppose
$a=\max_v\dim\D v\ge\max_v\dim\D^t v$, so $a\ge\sqrt\Delta$
by Lemma~\ref{ev}. Drop any zero terms. Let $H$ be the common
kernel of the active left forms of the resulting formula.
For $A\in H$, $(Av)^tXv=\pair X{Avv^t}=0$ for all $X\in\D$.
Taking $v$ generic for both spaces gives $\dim Hv\le n-a$,
so the left forms span at least $G(a)$ dimensions.

All nonzero right forms are nonzero on $vv^t$ for generic $v$,
as these symmetric matrices span $S$. The slice there has rank $a$
since $Av$ ranges over $V$ for $v\ne0$, by a change of basis and
variation of one column of a symmetric matrix. The output vectors
span $\D^*$ since the full products span $M_n$. Sylvester's rank
inequality for the slice gives
\[
 L\ge \Delta+G(a)-a
 \ge \Delta/2+n\sqrt{\Delta}-n/2.
\]
Here $nx-x^2/2$ is increasing on $[0,n]$ and $a/2\le n/2$.
Solving for $\sqrt{\Delta}/n$ proves the bound.
\end{proof}

\subsection{Restriction of the right input}
Let $T\subseteq S$ have dimension $w$, and suppose $L$ products
compute $AB$ on $S\times T$. Define
\[
 u(z)=\tfrac32\left(1-\sqrt{1-\tfrac23\min(z,4/3)}\right),
 \qquad P(z)=u(z)^2/2.
\]
\begin{lemma}\label{input}
For $z=L/N$,
\begin{equation}\label{rightbound}
 w/N\le P(z)+(z+1/4)/n .
\end{equation}
\end{lemma}
\begin{proof}
Take $v$ generic and write $a=\dim Tv$. The products span at least
$na$ dimensions. Indeed, take $n$ independent generic vectors $v_i$.
The spaces of products $v_i v_i^t T=v_i(Tv_i)^t$ are in direct sum.
On substituting $vv^t$ for the left input all nonzero left forms
are active and the slice rank is $a$. The right forms span $T^*$
by evaluation at the identity on the left. Dropping zero terms and
applying Sylvester gives
\begin{equation}\label{first}
 L\ge na+w-a,\qquad
 w\le (1-1/n)(w-a)+L/n.
\end{equation}
If $w=a$, inequality \eqref{rightbound} follows already.

Suppose $w>a$. Let $x$ be the integer with
$D(x)<w-a\le D(x+1)$. We show
\begin{equation}\label{key}
 L\ge n+2nx-\tfrac23x^2+x/3-1/24.
\end{equation}
Let $E=\{B\in T:Bv=0\}$. By Lemma~\ref{ev} its matrices are
supported on $Tv$. If $T$ has a nonalternating member, set
$P_0=Tv\cap v^\perp$, of dimension $a-1$, and $y=x$.
Otherwise set $P_0=Tv$, of dimension $a$, and $y=x+1$.
In either case $E\subset S_{P_0}$ and
$\dim P_0-y=a-1-x$. By Lemma~\ref{ev},
$D(x)<w-a\le D(a)-a=D(a-1)$, so $x\le a-2$ and $a-1-x>0$.

For each subset $J$ of formula indices put
\[
 E_J=\{B\in E:b_i(B)=0\ \text{for all }i\notin J\},\qquad
 U_J=\sum_{B\in E_J}\im B\subseteq P_0.
\]
Choose $W\subset P_0$ of dimension $a-1-x$ in general position
with respect to all $U_J$ at once. Thus
$\dim(W\cap U_J)=\max(0,\dim U_J-y)$.
Such a choice follows by maximizing the ranks of the concatenations
of basis columns with the variable columns of $W$. This choice precedes
the selection of the active terms.

In a basis matrix for $P_0$ beginning with $W$, require the last
$y\times y$ block of the symmetric coefficient matrix to vanish.
This imposes at most $D(x)$ equations on $E$. In the alternating
case there are only $\binom{x+1}2=D(x)$ equations.
Thus some nonzero $B\in E$ has, by congruence, coefficient matrix
\[
 \begin{pmatrix} C & Y\\ Y^t&0\end{pmatrix}.
\]
Write $s=\rk B$, $t=s/2$ and let $J$ consist of the indices active
on $B$. The image projects modulo $W$ with dimension $\rk Y$.
It also meets $W$ in at least $\rk Y$ dimensions, by the last
$y$ columns. Consequently $\dim(\im B\cap W)\ge t>0$.
General position now gives
\[
 \dim U_J\ge y+t\ge x+t,\qquad a\ge x+1+t .
\]

If $A$ annihilates the left forms on $J$, then $AB'=0$ for every
$B'\in E_J$. Hence $A$ kills $U_J$, and the active left forms span
at least $G(\dim U_J)$ dimensions. The active output matrices span
at least $na-(L-|J|)$ dimensions. The slice $A\mapsto AB$ has rank
$G(s)$, since its kernel is $S_{(\im B)^\perp}$. Sylvester gives
\[
\begin{aligned}
 L&\ge na+G(\dim U_J)-G(s)\\
  &\ge n(x+1+t)+G(x+t)-G(2t)\\
  &= n+2nx-\tfrac23 x^2+x/3-1/24
       +\tfrac32\bigl(t-(x+1/2)/3\bigr)^2 .
\end{aligned}
\]
This proves \eqref{key}, including odd $s$.

For the last rounding step put $B_n(r)=2nr-2r^2/3$ and
$b=x+1/2+x/(2n)$. We have $0\le b\le n$ since $x\le a-2$.
Expanding shows
\[
 B_n(b)-B_n(x)=n+x/3-2x^2/(3n)-\tfrac23(1/2+x/(2n))^2
 \le n+x/3-1/24 .
\]
Thus $L\ge B_n(b)$ implies $nu(z)\ge b$ by monotonicity on $[0,n]$,
also when $z\ge4/3$. Finally,
\[
 \tfrac n4+\tfrac{b^2}2-(1-1/n)D(x+1)
 =\frac{(x-n/2+7/8)^2}{n}+\frac{15}{64n}+\frac{x^2}{8n^2}.
\]
Use $w-a\le D(x+1)$ in \eqref{first} to get
$w\le n/4+NP(z)+L/n$, as required.
\end{proof}

\section{An explicit inequality for every size}\label{samples}
Choose $n\ge2$ and an even integer $2\le\ell\le n$. Use $k=1$ over
any finite field, or $k=2$ over $\F_2$. Put
\[
 Q=q^k,\qquad p=1-1/q,\qquad c=\frac{p}{1-1/Q},\qquad \epsilon=q^{-\ell}.
\]
For a trial ratio $0\le R\le2$ write $\mu=R/q$, $\nu=R/Q$ and set
\begin{align*}
 \sigma_m&=\frac{R(m-1)}{nm^2}+R^2(1-1/m)^2\epsilon,\\
 E(R)&=\frac{c\sigma_Q}{1+2\nu}+\frac98 \sigma_q+
       \left(\frac35+\frac1n\right)Rp\epsilon+\frac{\mu+1/4}{n}.
\end{align*}
Here $\sigma_m$ depends on $R$ and is a bound for a second moment.
The functions $\chi$ and $P$ are those of Section~\ref{space}.

\begin{theorem}\label{finite}
If $R_q(n)\le Rn^2$, then
\begin{equation}\label{test}
 pR+c\chi\bigl(\nu+1/(2n)\bigr)+P(\mu)+E(R)
 \ \ge\ c+\frac{D(n-\ell)}{n^2}.
\end{equation}
\end{theorem}
The left side increases with $R$. In particular $\sigma_Q/(1+2R/Q)$
is nondecreasing, since both $R$ and $R^2$ divided by $1+2R/Q$
are nondecreasing. It suffices to prove \eqref{test} with
$R=r/N$ for a minimal formula of length $r\le 2N$.

\subsection{Multiplicity and sampling}
Each projective class of the left forms occurs at most $n$ times.
Indeed, for a representative $a$ choose a symmetric rank-one matrix
$A_0$ with $a(A_0)=1$, possible since rank-one symmetric matrices
span $S$ and can be rescaled. Substitute $A-a(A)A_0$ in the formula
and add $a(A)A_0B$ using $n$ products. A larger class contradicts
minimality.

For a positive integer $j$ let $Z_j$ be the sum of $j$ independent
matrices $\lambda xx^t$ with $x$ uniform in $\F_q^n$ and $\lambda$
uniform in $\F_q^\times$, independently. For a fixed nontrivial
additive character $\psi$ and any nonzero form $f$ on $S$, the
quantity $\theta_f=\E\psi(f(\lambda xx^t))$ is real, depends only
on the projective class of $f$, and satisfies $|\theta_f|\le 1/q$.
Indeed, the average over $\lambda$ is $1$ at zero and $-1/(q-1)$
elsewhere. The quadratic $f(xx^t)$ is nonzero. If its polarization
has rank at least two, square the modulus of the average over $x$
for fixed $\lambda$. With the two variables written as $x,x+y$,
orthogonality removes every $y$ outside the radical, leaving at most
$q^{-2}$ in modulus. Otherwise the quadratic is a nonzero multiple
of the square of a linear form. This follows by diagonalization in
odd characteristic and by taking square roots of the coefficients
in characteristic two, where the polarization is alternating.
Its zero probability is $1/q$, giving average zero over $x,\lambda$.

For $k=1$ take $A_1=Z_\ell$. For $k=2$ take independent copies
$X,Y,Z$ of $Z_{\ell/2}$ and set $A_1=X+Y$, $A_2=Y+Z$.
For representatives $s$ of the projective points put $A_s=\sum s_i A_i$
and define
\[
 I_s=\{j:a_j(A_s)=0\},\quad I_*=\bigcap_s I_s,\quad
 z_s=|I_s|/N,\quad z_*=|I_*|/N.
\]
In the pair case the third sample is $X+Z$. Every $A_s$ has rank at most $\ell$. Each nontrivial joint
character of $(A_1,\ldots,A_k)$ has expectation of modulus at
most $\epsilon$. In the binary pair case the factors for a pair of
linear forms $f,g$ involve $f,f+g,g$, at least two of which are
nonzero. For the special joint character defined by a nonzero
multiple vector of a single form $f$, the expectation is
$\theta_f^\ell\ge0$ in both constructions.

For $(z,m)=(z_s,q)$ or $(z_*,Q)$ we obtain
\begin{equation}\label{mom}
 0\le \E(z-R/m)\le R(1-1/m)\epsilon,\qquad
 \E\bigl[(z-R/m)^2\bigr]\le \sigma_m .
\end{equation}
Indeed, by character orthogonality $mN(z-R/m)$ is a sum of
$r(m-1)$ characters, one per index and nonzero multiplier vector.
The first assertion follows from the special expectations.
In the squared modulus each indexed character has at most $n$
identical partners by the multiplicity bound. Indeed, for a given
index $j$ and multiplier vector $u\ne0$, an index with form
$\lambda a_j$ must use the unique multiplier $\lambda^{-1}u$.
For every other pair
the difference of the indexing forms is nonzero. Bounding its
expectation in modulus by $\epsilon$ proves the second assertion.

\subsection{Counting an output basis}
For each $s$ let $T_s=\bigcap_{j\notin I_s}\ker b_j$ and
$V_s=\Span\{C_j:j\notin I_s\}$, with normalized dimensions $w_s,v_s$,
respectively. Let $V_*$ be defined using $I_*$, with normalized
dimension $v_*$. The slice $B\mapsto A_sB$ has rank at most
$d-D(n-\ell)$. Its two factors on the active positions have ranks
$d-Nw_s$ and $Nv_s$. Hence
\[
 v_s\le R-z_s-D(n-\ell)/N+w_s.
\]
An index outside $I_*$ is active at a fraction $c$ of the projective
points. Choose a basis of $V_*$ among its generating vectors. The
active part of this basis remains independent at every point.
Writing a bar for the average over $s$ gives
$\bar v\ge cv_*$ and $R-\bar z=c(R-z_*)$.

Only terms in $I_s$ are needed on $S\times T_s$, and only terms in
$I_*$ are needed for the output functionals annihilating $V_*$.
By Lemmas~\ref{output} and \ref{input},
\[
 1-v_*\le\chi(z_*+1/(2n)),\qquad
 w_s\le P(z_s)+(z_s+1/4)/n .
\]
Combining these inequalities gives the pointwise estimate
\begin{equation}\label{pointwise}
 c\left(R-z_*+\chi(z_*+1/(2n))\right)
 +\overline{P(z_s)}+(\bar z+1/4)/n
 \ \ge\ c+D(n-\ell)/N .
\end{equation}

\subsection{Two quadratic majorants}
For $t=1/(2n)$, $s=\sqrt{1+2(\nu+t)}$ and $y\ge0$,
\[
 \chi(y+t)=\chi(\nu+t)+(2-2/s)(y-\nu)
 +\frac{4(y-\nu)^2}{s(s+\sqrt{1+2(y+t)})^2}.
\]
The last coefficient is at most $1/(1+2\nu)$ since
$(s+1)^2\ge4s$. As $\nu\le1$ and $n\ge2$, we have $s<2$.
Thus the coefficient of $y-\nu$ in $\chi(y+t)-y$ is nonpositive.

For $\mu\le1$ put $h=\sqrt{1-2\mu/3}$. For $0\le y\le4/3$,
\[
 P(y)=P(\mu)+\frac{u(\mu)}{2h}(y-\mu)
       +\frac{(y-\mu)^2}{2h(h+\sqrt{1-2y/3})^2}.
\]
This follows by subtracting the two identities
$y=2u(y)-2u(y)^2/3$ and $\mu=2u(\mu)-2u(\mu)^2/3$.
Since $h\ge 1/\sqrt3$ and $\sqrt{1-2y/3}\ge1/3$, the linear
coefficient is in $[0,3/5]$ and the last coefficient is at most
$9/8$. The upper bound with the actual linear coefficient and
quadratic coefficient $9/8$ extends to $y>4/3$, where $P$ is
constant and the majorant increases.

Take expectations in \eqref{pointwise}. For $z_*$ use
$\E(z_*-\nu)\ge0$ with the nonpositive linear coefficient.
For $z_s$ use the upper bound on the mean shift in \eqref{mom}.
The quadratic terms cost at most $c\sigma_Q/(1+2\nu)$ and $9\sigma_q/8$.
Since $c(R-\nu)=pR$, this proves Theorem~\ref{finite}.\hfill$\square$

\subsection{Constant checks}
Take even $\ell\to\infty$ with $\ell=o(n)$.
The limiting residual, left minus right in \eqref{test}, is
\begin{equation}\label{limit}
 pR+c\chi(R/Q)+P(R/q)-c-1/2.
\end{equation}
For each row below the residual is strictly negative at the left
endpoint and strictly positive at the right endpoint.
\[
\begin{array}{cccc}
 \toprule
 q&k&\text{Left}&\text{Right}\\
 \midrule
 2&2&1.8236&1.8237\\
 3&1&1.8097&1.8098\\
 4&1&1.7748&1.7749\\
 5&1&1.7393&1.7394\\
 \bottomrule
\end{array}
\]
To check either sign, expand the squares to get
$a-b\sqrt{x}-e\sqrt{y}$ with $b,e,x,y>0$. If $a>0$, compare
$a^2-b^2x-e^2y$ with $2be\sqrt{xy}$ by checking the sign and
squaring when positive. This uses only rational arithmetic.
By continuity one can increase each left endpoint slightly and
still obtain a negative residual for all sufficiently large $n$.
This proves the two liminf bounds in Theorem~\ref{main}.
The right endpoints bound the roots of this test alone.

\section{Deleting terms in a bilinear formula}\label{deletion}
We return to an arbitrary field $K$. The following notation will
be used in the binary argument and in Appendix~\ref{basis}.
Fix a formula with no zero terms.
For a set $I$ of indices put
\[
 \begin{aligned}
 H=H(I)&=\bigcap_{i\in I}\ker a_i,&
 T=T(I)&=\bigcap_{i\notin I}\ker b_i,\\
 \D_I&=\{X:\pair X{C_i}=0\text{ for }i\notin I\},&
 p(I)&=|I|-\dim\D_I.
 \end{aligned}
\]
Write $m=\dim H$, $w=\dim T$, $U=\sum_{B\in T}\im B$ and $h=\dim U$.
Recall the spaces $S_U$ from Section~\ref{space}. The formula gives
$HT=0$, so $H\subseteq S_{U^\perp}$ and $T\subseteq S_U$. Thus
\begin{equation}\label{spaces}
 m\le D(n-h),\qquad w\le D(h).
\end{equation}
We use only $\dim U^\perp=n-h$, even if $U$ is degenerate.

\begin{lemma}\label{delete}
Let $A_0$ be symmetric of rank $\rho$, possibly over an extension
of $K$, and let $I=\{i:a_i(A_0)=0\}$. Then
\begin{equation}\label{loss}
 r\ge n^2+D(n-\rho)+p(I)-w .
\end{equation}
\end{lemma}
\begin{proof}
The kernel of $B\mapsto A_0B$ is $S_{\ker A_0}$ over the extension.
The map factors through $r-|I|$ coordinates. The first map has rank
$d-w$ and the second has rank $n^2-\dim\D_I$, since the nonzero
multipliers $a_i(A_0)$ do not affect either rank. Sylvester's
inequality gives
\[
 d-D(n-\rho)\ge d-w+n^2-\dim\D_I-(r-|I|).
\]
The spaces defined over $K$ by the chosen index set retain their
dimensions after extension.
\end{proof}

\begin{lemma}\label{eval}
Over an algebraic closure, let $\alpha=\max_v\dim Hv$. Then
\begin{equation}\label{evaluation}
 m\le D(\alpha),\qquad p(I)\ge d-m-n+\alpha.
\end{equation}
\end{lemma}
\begin{proof}
The first bound is Lemma~\ref{ev}. For the second, take $v$
attaining $\alpha$ with all $b_i(vv^t)\ne0$. Such $v$ exist since
the matrices $vv^t$ span $S$. On $\D_I$ consider the map to $S^*$
\[
 X\longmapsto\big[A\longmapsto (Av)^tXv\big]
 =\sum_{i\in I}\pair X{C_i} b_i(vv^t)a_i .
\]
For $A\in H$ this vanishes, so $Xv\in(Hv)^\perp$.
The map factors through $Xv$ and has rank at most $n-\alpha$.
On the other hand, $X\mapsto(\pair X{C_i} b_i(vv^t))_{i\in I}$
is injective on $\D_I$, by output spanning and the definition of
$\D_I$. The second map, $(x_i)_{i\in I}\mapsto\sum_{i\in I}x_i a_i$
on the entire coordinate space, has rank $d-m$.
Sylvester's inequality therefore gives
\[
 n-\alpha\ge\dim\D_I+d-m-|I|=d-m-p(I).
\]
\end{proof}
Adding an index to $I$ increases $\dim\D_I$ by at most one, so
$p(I)$ is nondecreasing under inclusion.

Put $\nu(s)=\min\{j\ge0:D(j)\ge s\}$. Since $s-\nu(s)$ is nondecreasing
on nonnegative integers, \eqref{spaces} and \eqref{evaluation} give
\begin{equation}\label{hbound}
\begin{aligned}
 p(I)&\ge d-n-m+\nu(m)\ge d-D(n-h)-h,\\
 p(I)-w&\ge h(n-h-1)+D(h)-w .
\end{aligned}
\end{equation}
For $X\in\D_I$ and a general $A_0$ the equations $\pair X{A_0B}=0$ for all symmetric
$B$ say that $A_0X$ is alternating. We do not infer $A_0X=0$ for
$\rho>1$.

\section{Zero sets over the binary field}\label{zero}
Suppose $n\ge5$ and that \eqref{plus} fails. We can take a formula
with no zero terms and length exactly
\[
 r=n^2+d-1 .
\]
Indeed, remove zero terms and, if necessary, split a nonzero output
factor into a sum of two nonzero matrices. We do not assume minimality.

For a nonzero vector $x$ over an extension of $\F_2$, put
\[
 A_0=xx^t,\quad Q_i(x)=a_i(xx^t),\quad I=\{i:Q_i(x)=0\},\quad l=|I|.
\]
We keep $T,\D_I,U$ over $\F_2$. If the coordinates of $x$ span a space
of dimension $j$ over $\F_2$, the equation $x^ty=0$ on binary $y$
has codimension $j$. Every column of $B\in T$ and $X\in\D_I$ satisfies
this equation. Indeed $xx^tB=0$ on $T$, and $x^tXBx=0$ for all symmetric
$B$ over the extension when $X\in\D_I$. The vectors $Bx$ fill the space.
In particular $h\le n-j$.

We also use a generic point of a binary subspace $L$ of dimension $j$.
Take a linear combination of a basis of $L$ with algebraically
independent coefficients. Its coordinates span dimension $j$ over
$\F_2$, and $I$ selects precisely the quadratics vanishing identically
on $L$. For points over $\F_8$ only the dimension condition is used.

Equations \eqref{loss} and \eqref{hbound} give
\begin{equation}\label{dicho}
 p(I)\le w+n-1,\qquad h(n-h-1)+\delta\le n-1,\qquad \delta=D(h)-w.
\end{equation}
Call $x$ small if $h\le1$. When $n\ge6$ the only other possibilities
are $h=n-2,n-1$, since $h(n-h-1)\ge2(n-3)>n-1$ on $2\le h\le n-3$.
We call these points large. For $n=5$ we will exclude $h=2,3$ in
Appendix~\ref{five}.

\subsection{Large points}
For $n\ge6$ every large point has
\begin{equation}\label{many}
 l\ge M:=n^2+n-13 .
\end{equation}
Identify $T$ via a basis of $U$ with a subspace of codimension
$\delta$ in $\Sym_h(\F_2)$, preserving ranks. For uniform $B$ in this
space let $c=h-\rk B$. We first show
\begin{equation}\label{nullity}
 \E(2^c-1)\le1+(2^{\delta+1}-3)2^{-h}.
\end{equation}
The left side counts nonzero kernel vectors in expectation.
For fixed $v\ne0$, $\Pr(Bv=0)$ equals $2^{-h}$ times the number of
$u$ for which $u^tBv$ vanishes on the whole subspace, by orthogonality.
The pairs with $u=0$ total $2^h-1$. Each remaining pair defines
a nonzero functional in the annihilator of $T$ in the dual of $\Sym_h$.
Each of its $2^\delta-1$ nonzero elements has at most two ordered
representations, since evaluation on $zz^t$ gives the polynomial
$(u^tz)(v^tz)$ and factorization over $\F_2$ determines the unordered
pair. This proves \eqref{nullity}.

With $G$ as in Section~\ref{space}, at fixed $B$ of rank $s$ the map $A\mapsto AB$
has rank $G(s)$. Only indices in $I$ contribute on $T$, and each $b_i$
is nonzero on at most half of $T$. Hence
\[
 l\ge2\E G(h-c)\ge2G(h)-2(n-h+1)\E(2^c-1).
\]
The last step sums $n-h+t\le(n-h+1)2^{t-1}$ for $1\le t\le c$.
When $h=n-2$, \eqref{dicho} gives $\delta\le1$ and the bound is
$n^2+n-12-6/2^{n-2}$. When $h=n-1$ we have $\delta\le n-1$ and
the bound is $n^2+n-14+12/2^{n-1}$. Integrality gives \eqref{many}.

\subsection{Small points}\label{small}
For $X$ of rank $s$, the bilinear form
$C_X(A,B)=\pair X{AB}$ has rank at least $s(n+1-s)$. Indeed its
right kernel consists of $B$ for which $BX^t$ is alternating.
The map $B\mapsto BX^t$ has kernel of dimension $D(n-s)$.
Alternating matrices killing $\ker X^t$ form a space of dimension
$\binom{s}{2}$. Subtract these two dimensions from $d$.

For $X\in\D_I$ the binary word $(\pair X{C_i})_{i\in I}$ has weight
at least $\rk C_X$. This encoding is injective and has minimum distance
at least $n$ whenever $\D_I\ne0$. Moreover $s\le n-1$ by the column
condition above. Every nonzero word of weight at most $n+1$ comes
from rank one, since $s(n+1-s)\ge 2(n-1)>n+1$ for $2\le s\le n-1$.

If $h=0$ then $w=0$, $p(I)\le n-1$ and $l\le n$. Indeed, if
$l\ge n+1$, take $n+1$ positions $J\subseteq I$. Monotonicity of $p$
gives $\dim\D_J\ge2$. The three nonzero words of a two-dimensional
subcode have total weight at least $3n$ but at most $2(n+1)$.
If $h=1$ then $T=\langle yy^t\rangle$ for $y\ne0$ and $p(I)\le n$.
The same reasoning gives $l\le n+1$ since $3n>2(n+2)$. Also $l\ge n$
by the rank of $A\mapsto Ayy^t$.

For $u\ne0$ put $W_u=\{A\mapsto v^tAu:v\in V\}$. This space has
dimension $n$ and its quadratics are the products $(u^tx)(v^tx)$.

\begin{lemma}\label{factor}
If $x$ is small and $l\ge n$, the $a_i$ on $I$ contain a basis of
$W_u$ for some nonzero binary $u$.
\end{lemma}
\begin{proof}
A word of weight $n$ from $\D_I$ corresponds to $X=uv^t$.
The form $C_X(A,B)=(Au)^t(Bv)$ has rank $n$, so the active $n$
left forms give a basis of $W_u$. This covers $h=0,l=n$, since then
$\dim\D_I\ge1$.

Suppose $h=1$. The left forms active on $yy^t$ span a space containing
$W_y$, by the map $A\mapsto Ayy^t$. If this span has dimension $n$
we are done. Otherwise $l=n+1$, all the $a_i$ on $I$ are independent
and all $b_i(yy^t)=1$ there. Isolating these terms one at a time
shows that every $C_i$ on $I$ has all rows in $\langle y^t\rangle$.

We still have $\dim\D_I\ge1$. It remains to consider a word of weight
$n+1$ from $X=uv^t$. Independence of the $a_i$ and full support
imply that the $b_i$ on $I$ span exactly $W_v$. Interchange the inputs
and transpose the output. At a generic point of $v^\perp$ all the
quadratics from these $b_i$ vanish. Now $h'\le1$ and $l'\ge n+1$,
forcing $h'=1$ with zero set exactly $I$. Thus some $A\ne0$ has
$a_i(A)=0$ off $I$. For every symmetric $B$, all rows of $AB$ then
lie in $\langle y^t\rangle$. This is impossible since a nonzero row
$z^t$ of $A$ gives arbitrary $z^t B$.
\end{proof}

\begin{cor}\label{unique}
If no generic point of a binary subspace has $h=2$, at most one $u$
can occur in Lemma~\ref{factor}. At most two nonzero binary points
are small.
\end{cor}
\begin{proof}
A generic point of $u^\perp$ shows that at most $n+1$ forms lie
in $W_u$. For distinct $u,v$, unique factorization gives
$\dim(W_u\cap W_v)=1$. Two bases for these spaces would use at least
$2n-1$ indices vanishing at a generic point of $u^\perp\cap v^\perp$.
Here $h\le2$, so the hypothesis forces $l\le n+1$, a contradiction.
If $u$ occurs, every small point with $l\ge n$ satisfies $u^tx=0$,
since the entire $W_u$ vanishes there.

Distinct nonzero binary $x,y$ give words $(Q_i(x))_i,(Q_i(y))_i$
at distance at least $G(2)=2n-1$, by the rank of the slice at
$xx^t+yy^t$. At most one has $l<n$, since otherwise the two zero sets
would have symmetric difference at most $2n-2$. Two small points with $l\ge n$
would share at least $n$ zero positions from $W_u$, with at most
$n+1$ zeros each. This also contradicts the distance.
\end{proof}

\subsection{A lower bound on the total bias}
Assume $n\ge6$ through Section~\ref{eight}. Put $N_2=2^n$ and $\eta(Q)=\E_{x\in\F_2^n}(-1)^{Q(x)}$.
At least $N_2-3$ nonzero points are large by Corollary~\ref{unique}.
At zero all $r$ quadratics vanish. Hence
\begin{equation}\label{bias}
 \sum_i\eta(Q_i)\ge\frac{2((N_2-3)M+r)}{N_2}-r
 \ge\frac{61M-31r}{32}=\frac{29n^2+91n-1524}{64}\ge1 .
\end{equation}
Here $N_2\ge64$ and $6M-2r>0$.

\section{Counting zeros over the field of eight elements}\label{eight}
Choose $x\in\F_8^n$ uniformly subject to its coordinates spanning
$\F_8$ over $\F_2$. There are
\[
 V_{N_2}=(N_2-1)(N_2-2)(N_2-4)
\]
choices, by taking three independent binary rows of length $n$.
Every such point is small since $j=3$ excludes both large cases.
In the absence of a basis as in Lemma~\ref{factor} we have $l\le n-1$.
Otherwise at most two further zeros are possible, and only on one
hyperplane $u^tx=0$. A binary change of coordinates reduces this
condition to the vanishing of one coordinate. Thus
\begin{equation}\label{upper}
 \E l\le n-1+2\frac{(N_2/2-1)(N_2/2-2)(N_2/2-4)}{V_{N_2}}
 =n-1+2\frac{N_2/8-1}{N_2-1}<n-\frac34.
\end{equation}

\subsection{One quadratic form}
Let $Q$ be a nonzero binary quadratic form with polar form $P$,
$\eta=\eta(Q)$ and $e=2^{-\rk P}$. Taking the square of the character
average and using the change of variables $x,x+y$ gives
\[
 \eta^2=\E_{y\in\F_2^n}\mathrm{1}_{\rad P}(y)(-1)^{Q(y)} .
\]
On the radical $Q$ is linear over $\F_2$. Hence $\eta=0$ or $\eta^2=e$.
A nonzero form with zero polarization is a square with $\eta=0$.
Otherwise the polar rank is positive and even, so every nonzero
$\eta$ is $\pm 2^{-t}$ for some integer $t\ge1$.

For $j=1,2,3$ let $Z_j$ be the probability of a zero when the coordinates
are independent uniform elements of a fixed binary $j$-dimensional
subspace of $\F_8$, with no spanning condition. Then
\begin{equation}\label{threeprobs}
 Z_1=\frac{1+\eta}{2},\qquad
 Z_2=\frac{1+3\eta+3\eta^2+e}{8},\qquad
 Z_3=\frac{1+7\eta^3}{8}.
\end{equation}
The first identity is homogeneity. For the second, write
$x=\lambda y+\mu z$ with $\lambda,\mu$ a basis of the chosen plane.
The elements $\lambda^2,\mu^2,\lambda\mu$ are independent since
$\lambda/\mu$ has degree three. Thus we need
$Q(y)=Q(z)=P(y,z)=0$, equivalently $Q(y)=Q(z)=Q(y+z)=0$.
Expand the three zero indicators. The vectors $y,z,y+z$ are pairwise
independent and the product of the three signs is $(-1)^{P(y,z)}$,
of mean $e$.

For $j=3$ take $\theta^3=\theta+1$ in $\F_8$. With
$\Tr(z)=z+z^2+z^4$, the pairing $\Tr(ab)$ in the basis
$1,\theta,\theta^2$ has matrix $1\oplus\left(\begin{smallmatrix}
0&1\\1&0\end{smallmatrix}\right)$. Hence
$1+\theta,1+\theta^2,1+\theta+\theta^2$ is an orthonormal basis.
In those coordinates $\Tr Q(x)$ is the sum of three independent
copies of $Q$ on binary vectors. The mean of $(-1)^{\Tr(cQ(x))}$
is the same for every nonzero $c$, by scaling $x$ by a square root
of $c$. Orthogonality gives the last identity in \eqref{threeprobs}.

Write $Z_*$ for the probability of a zero subject to the spanning
condition. Then
\begin{equation}\label{mobius}
 V_{N_2} Z_*=N_2^3Z_3-7N_2^2Z_2+14N_2Z_1-8 .
\end{equation}
Subtract the seven planes. Each line lies in three planes, so add
each line twice. The zero vector has been counted $1-7+14=8$ times
and must be removed.

\subsection{A lower bound for the mean}
Set
\[
 C=\frac{25}{32}N_2^3-\frac{21}{2}N_2^2+56N_2-64,\qquad
 B=\frac{21}{16}N_2^3-14N_2^2+56N_2.
\]
Substitution in \eqref{mobius} gives
\begin{equation}\label{envelope}
\begin{aligned}
 8V_{N_2} Z_*-C-B\eta
 &=
 7N_2^3\left(\eta+\tfrac12\right)
 \left(\eta-\tfrac14\right)
 \left(\eta-\tfrac14-\tfrac4{N_2}\right)
 +7N_2^2(\eta^2-e).
\end{aligned}
\end{equation}
For $\eta\ne0$ the last term vanishes and the product is nonnegative,
since $\eta\in[-1/2,1/4]\cup\{1/2\}$ and $N_2\ge64$. For $\eta=0$
the right side equals $7N_2^2(N_2/32+1/2-e)\ge0$. Also
\[
 \frac C{8V_{N_2}}\ge\frac{41}{465},\qquad
 \frac B{8V_{N_2}}\ge\frac{24}{155}.
\]
Indeed the two differences, multiplied by $8V_{N_2}$, have zero constant
term in $N_2-64$. The coefficients in degrees one to three are respectively
\[
 \left(\frac{41304}{155},\frac{1675}{186},\frac{1129}{14880}\right),
 \qquad
 \left(\frac{40808}{155},\frac{274}{31},\frac{183}{2480}\right).
\]
We apply the lower estimate on $B$ only after summing \eqref{envelope},
using positivity of the total bias in \eqref{bias}. This gives
\[
 \E l\ge\frac{rC+B\sum_i\eta(Q_i)}{8V_{N_2}}
 \ge\frac{41r}{465}+\frac{24}{155}.
\]
For $n\ge7$, $41r/465>n-3/4$ by substitution of
$r=(3n^2+n)/2-1$ and the increasing first differences from seven
onwards. This contradicts \eqref{upper}.

For $n=6$ we have $r=56$ and $\E l\ge2368/465>5$.
Thus a basis in Lemma~\ref{factor} must occur. Of its six quadratics
at most one is a square. At least five are products of independent
linear forms, each with $\eta=1/2$. For $N_2=64$ the right side of
\eqref{envelope} divided by $8V_{N_2}$ contributes an extra $64/1395$
for each of the five. Consequently
\[
 \E l\ge\frac{2368}{465}+\frac{320}{1395}
 =\frac{7424}{1395}>\frac{47}{9}=5+2\frac{8-1}{63},
\]
again contradicting \eqref{upper}. This proves Theorem~\ref{binary}
for $n\ge6$.\hfill$\square$
\section{Comparison with unrestricted multiplication}\label{border}
The trilinear form for $\mm_n$ is
$\sum_{i,j,k=1}^n X_{ij}Y_{jk}Z_{ki}$.
Assign each summand to the first of $i,j,k$ attaining their minimum,
in that priority order. This partitions the form into three pieces.
For each piece, cyclically rotate the factors so that the chosen index
is the middle index $j$ in the displayed contraction. The conditions
are now a lower triangular condition on $X_{ij}$ and an upper
triangular condition on $Y_{jk}$, allowing strict inequalities. Before rotation the three cases are
\[
 (i\le j,\ i\le k),\qquad (j<i,\ j\le k),\qquad (k<i,\ k<j).
\]

A triangular piece is a degeneration of a symmetric product.
Use a parameter $t\ne0$ and $D_t=\operatorname{diag}(t^1,\ldots,t^n)$.
On the allowed lower triangle put $A_{ij}=t^i X_{ij}$ and fill by
symmetry. On the allowed upper triangle put $B_{jk}=t^kY_{jk}$
and fill by symmetry. Omitted diagonal entries are zero. Then
$D_t^{-1}A$ and $BD_t^{-1}$ are polynomial matrices. Their desired
entries have exponent zero and the reflected off-diagonal entries
have positive exponents. The constant term of
$D_t^{-1}AB D_t^{-1}$ gives exactly the desired product. Pair the
output $P$ by $\tr(ZP)=\pair{Z^t}P$ and undo the cyclic permutation.
For every $t\ne0$ this uses at most the ordinary rank of the
corresponding symmetric product. The output scaling and the substitutions in all three factors are
linear for fixed $t$.

For the third piece the chosen index is strictly below both others.
Reindex the two outer indices by subtracting one while leaving the
middle index unchanged. All three are now in $1,\ldots,n-1$ and
both conditions are weak, so order $n-1$ suffices. Summing the three
polynomial families gives the first inequality of \eqref{transfer}
by taking the limit over the algebraic closure.

For the second inequality restrict both inputs of an order-$n$
formula to the leading block of size $n-1$. In the original formula
choose $2n-1$ output matrices whose images form a basis modulo that
leading block, possible by output spanning. Project onto the block
along their span. This fixes the restricted products and kills those
$2n-1$ terms. Thus $R_K(n-1)\le R_K(n)-(2n-1)$, completing
\eqref{transfer}.

In particular, \emph{assuming} the geometric border rank lower
bound $\underline R_{\overline K}(\mm_n)\ge n^{9/4}$ from \cite{openai},
we obtain
\begin{equation}\label{external}
 R_K(n)\ge\left\lceil\frac{n^{9/4}+2n-1}{3}\right\rceil .
\end{equation}
This use of \cite{openai} concerns geometric border rank.
No division by two from a conversion of general circuits is needed.
The reduction itself also holds without this external estimate.

\section{Bounds at specific sizes}\label{examples}
\subsection{Comparing direct bounds and the conditional estimate}
\begin{table}[ht]
\caption{Lower bounds on the number of products. Only the last
column uses the external estimate in \cite{openai}.}
\label{table}
\centering
\small
\begin{tabular}{rrrrrr}
\toprule
$n$ & \multicolumn{1}{c}{App.~\ref{basis}, $\F_2$} & \multicolumn{2}{c}{Theorem~\ref{finite}}
& \multicolumn{1}{c}{Theorem~\ref{sparse}} & \eqref{external}\\
 & & $\F_2$ & $\F_3$ & $\F_2$ & any field\\
\midrule
32    & 1\,588 & 1\,609 & 1\,651 & 1\,465 & 833\\
100   & 16\,285 & 17\,048 & 17\,311 & 15\,670 & 10\,608\\
256   & 109\,227 & 115\,919 & 116\,390 & 109\,664 & 87\,552\\
512   & 441\,194 & 470\,240 & 469\,404 & 453\,314 & 416\,000\\
800   & 1\,081\,626 & 1\,154\,313 & 1\,150\,179 & 1\,126\,750 & 1\,135\,103\\
1000  & 1\,692\,849 & 1\,807\,104 & 1\,799\,568 & 1\,778\,410 & 1\,875\,138\\
10000 & 170\,501\,112 & 182\,160\,646 & 180\,850\,419 & 189\,289\,300 & 333\,340\,000\\
\bottomrule
\end{tabular}
\end{table}
For each of the two sampling columns use a trial ratio one product
below the displayed length, divided by $n^2$. The pairs $(k,\ell)$
in row order are
\[
 \begin{array}{c|ccccccc}
 \F_2&(1,6)&(1,8)&(2,8)&(2,10)&(2,10)&(2,10)&(2,14)\\
 \F_3&(1,4)&(1,6)&(1,6)&(1,6)&(1,8)&(1,8)&(1,10)
 \end{array}
\]
and the exact residual in \eqref{test} is negative.
For the binary Krylov column take balanced block lengths with
$(k,m)$ respectively $(2,6),(3,20),(3,32),(3,47),(4,80),(4,84),(5,400)$.
The first column of bounds uses \eqref{explicit} with $\ell$ respectively
$3,5,8,10,11,12,18$.
For $n=24,25,26$ over $\F_2$, \eqref{explicit} with $\ell=2$ gives
$877,954,1035$, respectively, while the optimized test \eqref{test}
gives $872,951,1034$.
None of the columns asserts exact rank. These comparisons leave
the order-five interval $40\le R_2(5)\le63$ unchanged.

In a separate comparison for $\F_2$, the best certificate from
\eqref{test} in the indicated parameter family is strictly larger
than \eqref{external} at every integer $32\le n\le857$.
At $n=858$ the two values are $1\,328\,624$ and $1\,328\,655$,
respectively. The latter bound is strictly larger from there on.
The script checks through $n=1296$. For $n\ge1296$ the bound
\eqref{external} exceeds $2n^2$, the cap of our test.
For the search over even $\ell$, at any fixed trial ratio the
coefficient of $q^{-\ell}$ in $E(R)$ is below $11$ by $R\le2$.
Once $q^\ell>16n^2$ the potential gain is below $1/n^2$,
whereas $D(n-\ell)/n^2$ drops by at least $1/n^2$ in any further
step. The comparison concerns these two formulas only.

\subsection{An elementary family of formulas}
Over a commutative ring, count products of linear forms, additions
or subtractions, and scalings outside $\{0,1,-1\}$, in that order.
Copies and changes of sign are free. Choose any $e$ edges among
$c=\binom n2$ unordered pairs of different indices, and let $N(i)$
be the neighbors of $i$. Start entry $(i,k)$ with
\[
 h_i B_{ik},\qquad h_i=A_{ii}+\sum_{j\in N(i)} A_{ij}.
\]
For each chosen edge $i<j$ and column $k$, form
$A_{ij}(B_{jk}-B_{ik})$ once. Add it at $(i,k)$ and subtract it at
$(j,k)$. Symmetry of $A$ gives the required contributions in both rows.
For each remaining pair use the ordinary two row contributions,
sharing $A_{ij}B_{ij}$ at $(i,i)$ and $(j,j)$ by symmetry of $B$.

Each chosen edge costs $n$ products and every other pair costs $2n-1$.
There are $n$ summands at each output, $2e$ additions for the $h_i$
and $ne$ differences. These formulas attain
\begin{equation}\label{cost}
 \big(n^3-c-(n-1)e,\ n^2(n-1)+(n+2)e,\ 0\big),
 \qquad 0\le e\le c .
\end{equation}
At $e=c$ the length is $n^2(n+1)/2$. The family need not be optimal.
For example at order five an integral formula of length $63$ improves
on $75$.

\subsection{Examples and witnesses}
Each interval below combines a lower bound with an available formula.
For a ring we again take the least length of a bilinear identity over
that ring. We use \cite[Theorem~1.1]{uniform},
Theorem~\ref{binary} and the exact field results
of \cite{stapleton,reed-small} at orders two and three. Reduction to
$\F_2$ or $\F_3$ supplies lower bounds over $\Z$ or $\Z[1/2]$,
respectively. The upper bounds over $\Q$ use
$n(n+1)(2n+1)/6$ from \cite[Theorem~2.3]{reed}.
\[
\begin{array}{rcccc}
 \toprule
 n&\F_2&\Z&\F_3\text{ and }\Z[1/2]&\Q\\
 \midrule
 2&6&6&5&5\\
 3&15&15&14&14\\
 4&24\text{--}33&24\text{--}33&24\text{--}32&24\text{--}30\\
 5&40\text{--}63&40\text{--}63&38\text{--}56&38\text{--}55\\
 6&57\text{--}101&57\text{--}101&55\text{--}94&55\text{--}91\\
 7&77\text{--}151&77\text{--}152&75\text{--}146&75\text{--}140\\
 8&100\text{--}220&100\text{--}231&98\text{--}213&98\text{--}204\\
 9&126\text{--}319&126\text{--}319&124\text{--}298&124\text{--}285\\
 10&155\text{--}428&155\text{--}428&153\text{--}402&153\text{--}385\\
 \bottomrule
\end{array}
\]
For $\Z[1/2]$ at orders six through ten we use
$n(n+1)(2n+1)/6+\lfloor(n-1)^2/4\rfloor-3$
from \cite[Theorem~3.3]{reed}. The supplementary formulas include
the shorter small cases and nine witnesses derived from the Machina
Visualis catalogue. We record the file names, digests, retained
indices and terms in \texttt{data/projections.json}.
Two principal restrictions at order five give lengths $33$ and
$32$ at order four. In \texttt{ss7\_r152\_q.scheme.txt}, only terms
$129$ and $141$ have fractions, indexing from zero. In both, the
first factor is divisible by three. Dividing it by three and
multiplying the output factor by three makes the formula integral.
The resulting coefficients have absolute values at most four.
At orders seven and eight the shorter binary formulas come from
formulas with denominator three, which cannot be reduced modulo three.

\subsection{Reproduction}
The checks run offline with Python 3.10 or later and its standard
library. Run \texttt{python3 -IB verify.py} in the extracted directory
with assertions enabled.

The program checks the numerical
tables, interval endpoints, matrix subspaces and Krylov chains in
small dimensions, the sampling moments and all constant terms of the
degeneration through order twelve. It also checks the finite
arithmetic in the binary argument and Appendix~\ref{five},
tests \eqref{cost} on $1248$ graphs and compares all $740\,255$
coefficients of fourteen formulas with the product.

Run \texttt{python3 -IB bounds.py 24 32 100 1000 --q 2 3} for
bounds at specific sizes. Add \texttt{--exponent} to include
\eqref{external} in a separate column. The finite computations
check individual cases of the proofs. They do not verify the
external results used for comparison.

\appendix
\section{The binary case of order five}\label{five}
\setcounter{equation}{0}
\renewcommand{\theequation}{A\arabic{equation}}
\renewcommand{\theHequation}{A.\arabic{equation}}
Suppose a binary formula of length at most $39$ exists. As in
Section~\ref{zero} take $r=39$ with no zero terms. We have $d=15$
and $G(s)=15-D(5-s)$. For a projective point or line over $\F_2$
take a generic point of its underlying vector space $L$ of dimension
one or two. The set $I$ consists of the quadratics vanishing identically
on $L$. As before, write $l=|I|$. By \eqref{dicho},
\[
 p(I)\le w+4,\qquad h(4-h)+D(h)-w\le4,\qquad h\le5-\dim L.
\]
We will show that $h\in\{0,1,4\}$ and that $l\ge21$ if $h=4$.
Every projective line will then have $h\le1$. Counting zeros first
on points and then on lines will give incompatible bounds.

\subsection{Excluding dimension two}
If $h=2$, then $w=3$, $T=S_U$ and $p(I)\le7$. Among the eight
binary symmetric matrices of order two, three have rank one and
four have rank two. Summing the ranks of $A\mapsto AB$ over $B\in T$
gives $4l\ge3\cdot5+4\cdot9=51$, since each $b_i$ is active at
most four times. Hence $l\ge13$. Choose any thirteen positions
$J\subseteq I$. We have $p(J)\le7$. The binary code of
Section~\ref{small} for $\D_J$ has dimension at least six and
minimum distance $s\ge5$.

Delete the support of a word $v$ of weight $s$. For
$z\notin\langle v\rangle$, the weights of $z$ and $z+v$ sum to
$s$ plus twice the weight remaining after deletion. Their sum is at
least $2s$. Thus the kernel of deletion is exactly $\langle v\rangle$
and the remaining code has dimension at least five, length at most
eight and minimum distance at least three. Padding to length eight
and counting disjoint balls of radius one gives the contradiction
$2^5(1+8)>2^8$. This argument works for every nonzero $L$, as
required for Corollary~\ref{unique}.

\subsection{The restricted product in dimension three}
Let $t$ be the dimension spanned by $a_i\otimes b_i|_T$ for $i\in I$.
Choose a basis among them and collect output coefficients. This gives
a formula of length $t$ on $S\times T$. Put
$e=\dim\{X|_U:X\in\D_I\}$. If $X\in\D_I$ and $X|_U=0$, then
$\pair X{AB}=0$ for $B\in T$ because the transposed rows of $AB$
belong to $U$. The coefficients $\pair X{C_i}$ on $I$ give a relation
among these $l$ bilinear forms and determine $X$. Consequently
$\dim\D_I-e\le l-t$. Every $X\in\D_I$ has image in $L^\perp$, so
\begin{equation}\label{restricted}
 t\le p(I)+e,\qquad e\le(5-\dim L)h.
\end{equation}

Suppose $h=3$. Only $w=5,6$ can occur. For $w=5$ we have $p(I)\le9$.
By \eqref{evaluation}, $m\ge3$, since $m\le2$ would give
$\alpha\ge m$ and $p(I)\ge10$. Hence $H=S_{U^\perp}$ by dimension.
For $z\in U^\perp$ insert $zz^t\in H$ to obtain $z^tXBz=0$ for
every $X\in\D_I$ and $B\in S$. For nonzero $z$ the vector $Bz$ is
arbitrary, whence $\im X\subseteq U$. Now $e\le9$ and $t\le18$.
We prove $t>18$ in Section~\ref{weights} below.

If $w=6$ we have $t\le10+12=22$ by \eqref{restricted}, and
$T=S_U$. Take an invertible matrix $Q$ whose first three columns
form a basis matrix $P$ of $U$. Write $B=PDP^t$, transpose the
output, multiply on the left by a left inverse of $P$ and on the
right by $Q$. This gives the product
\[
 DY,\qquad D\in\Sym_3,\qquad Y=P^t A Q.
\]
The possible $Y$ are the first three rows of symmetric matrices of
order five. They form a space $E$ of dimension twelve and admit a
linear completion to $Q^t A Q$, so the formula restricts to this
product.

Use $K=\F_8$ from Section~\ref{eight}. Let $G_0$ be the nonsingular
Gram matrix of the trace pairing in a fixed binary basis and $M_a$
the matrix of multiplication by $a\in K$. Take $D=G_0M_a$, which
is symmetric because $\Tr(xay)=\Tr(yax)$. For $a\ne0$ the map
$L_a(Y)=G_0M_aY$ has a left inverse
\[
 R_a(Z)=\pi\big(M_{1/a}G_0^{-1}Z\big),
\]
where $\pi$ is a fixed projection onto $E$. In particular $R_a$
depends linearly on $1/a$.

Drop the forms identically zero on $K$, leaving $N_0\le t$ terms.
Let $n_b$ count occurrences of $a\mapsto\Tr(ba)$, $b\ne0$, and
let $w_a$ count the terms active at $a$. Nondegeneracy of the pairing
gives $\sum_b n_b=N_0$, and $\sum_{a\ne0}w_a=4N_0$. On the active
positions write $L_a=C_a V_a$ with the forms on $E$ as rows
of $V_a$ and output vectors as columns of $C_a$. Then
$R_a C_a V_a=I_{12}$, so $V_a R_a C_a$ is a projection of rank
twelve. The complementary projection $I_{w_a}-V_a R_a C_a$ has
rank $w_a-12$.

Take $J=\{\theta^{-1},\theta^{-2},\theta^{-4}\}$ with
$\theta^3=\theta+1$. Its elements have trace one, since
$\theta^{-1}=1+\theta^2$, and their inverses sum to zero. The $n_b$
positions indexed by $b$ are active at each $a\in b^{-1}J$.
Take the principal submatrices of the three complementary projections
on these positions, in the same order. Their sum is $I_{n_b}$.
Indeed the indicated rows of $V_a$ and columns of $C_a$ are fixed,
and the three $R_a$ sum to zero. Subadditivity of matrix rank gives
\[
 n_b\le\sum_{a\in b^{-1}J}(w_a-12),\qquad
 N_0\le3(4N_0-7\cdot12).
\]
Each nonzero $a$ belongs to exactly three triples as $b$ varies.
Hence $11N_0\ge252$ and $t\ge23$, a contradiction.

\subsection{Weights of slices}\label{weights}
Via a basis of $U$, identify $T$ with a subspace of $\Sym_h$
preserving matrix ranks. On this whole matrix space put
$g_0(B)=G(\rk B)$ and $\epsilon(B)=(-1)^{g_0(B)}$.
In a formula of length $t$ on $S\times T$ the number of active terms
at $B$ is at least $g_0(B)$. Its parity is a linear form $f(B)$
since the field is binary. Each parity mismatch costs at least one
further term. The expected number of active terms is at most $t/2$,
so
\begin{equation}\label{mismatch}
 t\ge 2\E_T g_0+1-\E_{B\in T}\big[\epsilon(B)(-1)^{f(B)}\big].
\end{equation}
Define $\widehat{g_0}(v)=\sum_{B\in\Sym_h}g_0(B)(-1)^{v(B)}$
and likewise $\widehat\epsilon(v)$. Extend $f$ linearly to $\Sym_h$.
For the annihilator $P=T^\perp$ in its dual, orthogonality gives
\[
 2^{D(h)}\E_T g_0=\sum_{v\in P}\widehat{g_0}(v),\qquad
 2^{D(h)}\E_T[\epsilon(-1)^f]=\sum_{v\in f+P}\widehat\epsilon(v).
\]

Let $K_j(B)$ count the $j$-dimensional subspaces of $\ker B$.
For nullity $k$ this equals
$\prod_{i=0}^{j-1}(2^k-2^i)/(2^j-2^i)$ when $j\le k$, and zero
otherwise. Substitution for $k=0,\ldots,h$ gives
\[
\begin{aligned}
 h=3:\quad g_0&=12-3K_1+2K_2-5K_3,\\
 h=4:\quad g_0&=14-2K_1+K_2-2K_3+11K_4,\\
 \epsilon&=1-2K_2+12K_3-110K_4\qquad(h=4).
\end{aligned}
\]
For a fixed $j$-dimensional space $J$, the matrices with
$J\subseteq\ker B$ are exactly $S_{J^\perp}$, spanned by the $xx^t$
for $x\in J^\perp$. The sum of the character $(-1)^{v(B)}$ on
this space is $2^{D(h-j)}$ if $Q_v(x)=v(xx^t)$ vanishes throughout
$J^\perp$, and zero otherwise. Let $a,b,c$ count subspaces of
dimensions one, two and three on which $Q_v$ vanishes.

\smallskip\noindent\textit{Dimension three.}
We get
$\widehat{g_0}(v)=768\,\mathrm{1}_{v=0}-24b+4a-5$, in particular
$\widehat{g_0}(0)=623$. For $v\ne0$ we have $b\le2$. Indeed,
vanishing on a hyperplane implies divisibility by its equation,
since a homogeneous binary quadratic is determined by its values
at basis vectors and their pairwise sums. If $b=2$ the two distinct
linear factors give $a=5$. Thus $\widehat{g_0}(v)\ge-33$ for
$v\ne0$. At $w=5$ we have $|P|=2$, giving
$t\ge2\E_T g_0\ge2(623-33)/64>18$. This excludes the remaining
case with $h=3$.

\smallskip\noindent\textit{Dimension four.}
Here
\[
 \widehat{g_0}(v)=14336\,\mathrm{1}_{v=0}-128c+8b-4a+11,\qquad
 \widehat\epsilon(v)=1024\,\mathrm{1}_{v=0}-16b+24a-110.
\]
At $v=0$ we have $(a,b,c)=(15,35,15)$, giving $12647$ and $714$.
For $v\ne0$ we claim
\[
 \widehat{g_0}(v)\ge-185,\qquad \widehat\epsilon(v)\le10,\qquad
 2\widehat{g_0}(v)-\widehat\epsilon(v)\ge-316 .
\]
When $c>0$ the quadratic is a square or a product of distinct linear
forms. Every subspace in the zero set is contained in at least one
of the factor hyperplanes, since a vector space is never the union
of two proper subspaces. The triples are $(7,7,1)$ and $(11,13,2)$.
For $c=0$ the first and third inequalities follow from $a\le14$
and $b\ge0$. For the second, fix a nonzero zero $x$ of $Q_v$.
At most four other zeros $y$ have polarization one with $x$.
Indeed, on the eight vectors with polarization one, if there are
any, translation by $x$ interchanges zeros and ones. Counting
ordered pairs of distinct nonzero zeros with polarization zero
therefore gives $6b\ge a(a-5)$. Consequently
$3a-2b\le a(14-a)/3\le49/3$. The number $a$ is odd because each
quadratic monomial has even weight. Hence $3a-2b\le15$.

By \eqref{dicho}, $w\ge6$ and $d_P=|P|\le16$. For $f\notin P$,
\eqref{mismatch} gives
\[
 1024t\ge2(12647-185(d_P-1))+1024-10d_P>20\cdot1024 .
\]
For $f\in P$, combine both sums to obtain
\[
 1024t\ge2\cdot12647-714-316(d_P-1)+1024>20\cdot1024 .
\]
Thus $l\ge t\ge21$ whenever $h=4$.

\subsection{Counting points and lines}
Write $W=\sum_i\wt(Q_i)$, counting ones on the $31$ nonzero binary
vectors. Corollary~\ref{unique} applies because dimension two has
been excluded. At most two points have $h\le1$. All other points
give at least $21$ zeros. If there are two exceptional points their
words have distance at least $G(2)=9$, so they give at least nine
zeros between them. With fewer exceptions at least thirty points
give $21$ zeros each. Hence
\[
 W\le31\cdot39-29\cdot21-9=591 .
\]

For a nonzero quadratic $Q$ denote by $M(Q)$ the number of projective
lines on which it vanishes. Put $a=\wt(Q)$, $z=31-a$ and let $r_0$
count nonzero zeros in the radical of the polarization. As in dimension
four, for a zero outside the radical exactly eight zeros now have
polarization one with it. Counting ordered pairs gives
$6M=z(z-9)+8r_0$. The weight $a$ is even. If $a\ne16$, the quadratic
vanishes on the radical, for otherwise translation would interchange
zeros and ones. An alternating form in odd dimension has nonzero
radical. Since the minimum of $(a-16)(a-22)$ on even integers is
$-8$, we get
\[
 6M-330+15a=(a-16)(a-22)+8r_0\ge0 .
\]
Thus $M\ge55-5a/2$. For a square we have $(a,M)=(16,35)$.
For a product of independent linear forms, counting the lines in
the two hyperplanes gives $(a,M)=(8,63)$. In both cases the excess
over this lower bound is at least $20$.

Each of the $155$ lines gives at most six zeros since $h\le1$.
Lines giving at least five lie in a single hyperplane $u^\perp$
by Lemma~\ref{factor} and Corollary~\ref{unique}. There are at most
$35$ of these lines. If any occur, the five quadratics in the basis
of $W_u$ supply an excess of at least $100$, greater than $2\cdot35$.
Summing in either case gives $55\cdot39-5W/2\le4\cdot155$.
Therefore $W\ge610$, contradicting $W\le591$. This proves
Theorem~\ref{binary} at order five. \hfill$\square$

\section{Splitting a common basis}\label{basis}
\setcounter{equation}{0}
\renewcommand{\theequation}{B\arabic{equation}}
\renewcommand{\theHequation}{B.\arabic{equation}}
Here we sample just one low-rank input. The sample length can be odd.
\begin{theorem}\label{common}
Over $\F_q$ let $n\ge2$ and $1\le\ell\le n$. Put
\[
 \begin{gathered}
 M=d(q-1),\quad a=d(q-2),\quad
 B_\ell=a^2+4M+4M(M-1+a)q^{-\ell},\\
 b=\max\left\{0,\left\lceil\frac{qd-\sqrt{B_\ell}}{2q}\right\rceil\right\},\\
 \Psi_n(b)=\min_{0\le f\le\lfloor n/2\rfloor}
 \big(\max\{f(n-f),\,b-D(f)\}-(n-f)\big)
 \end{gathered}
\]
with the minimum over integers. Then
\begin{equation}\label{explicit}
 R_q(n)\ge n^2+D(n-\ell)+\Psi_n(b).
\end{equation}
\end{theorem}
\begin{proof}
\emph{A common basis.}
In a minimal formula some set of $d$ indices gives a basis on each input. To see this,
apply the functional $\sum_j t_j(AB)_{jj}$ over the field of rational
functions in independent $t_j$. In the symmetric coordinates the
matrix of this bilinear form is diagonal with entries $t_j$ and
$t_j+t_k$ for $j<k$. Its determinant is nonzero in every characteristic.
Write this matrix as the product of the matrix of left forms, a diagonal
matrix of weights and the transpose of the matrix of right forms.
Cauchy--Binet gives a choice of columns with both minors nonzero.
Those minors are over the original field. Number the chosen terms
$1,\ldots,d$.

\emph{Splitting the basis.}
Choose $\ell$ independent pairs $(x_j,\lambda_j)$ uniformly in
$\F_q^n\times\F_q^\times$, and put
\[
 A_0=\sum_{j=1}^\ell \lambda_j x_j x_j^t.
\]
Let $z$ count the zeros of $a_i(A_0)$ for $1\le i\le d$.
We claim that one can attain $z,d-z\ge b$.

Fix a nontrivial additive character $\psi$. By the character
estimate of Section~\ref{samples}, for every nonzero $c\in S^*$,
$|\E\psi(c(A_0))|\le q^{-\ell}$. Write
\[
 Y=qz-d=\sum_{i=1}^d\sum_{\lambda\ne0}\psi(\lambda a_i(A_0)).
\]
There are $M$ terms and all the forms $\lambda a_i$ are distinct.
Hence $|\E Y|\le Mq^{-\ell}$ and, on expanding $|Y|^2=Y^2$,
$\E Y^2\le M+M(M-1)q^{-\ell}$. Since $q(2z-d)=2Y-a$ and $a\ge0$,
\[
 \E\big[q^2(2z-d)^2\big]\le a^2+4M+4M(M-1+a)q^{-\ell}=B_\ell.
\]
An outcome with square at most $B_\ell$ has $z,d-z\ge b$ by integrality.
In particular $2b\le z+(d-z)=d$, also for odd $d$.

\emph{The cost of deletion.}
Use the notation of Section~\ref{deletion} with $I=\{i:a_i(A_0)=0\}$
and $\rho=\rk A_0$ in a minimal formula.
The resulting $I$ contains $z$ independent left forms and its complement
contains $d-z$ independent right forms. Thus $m\le d-z\le d-b$
and $w\le z\le d-b$. By \eqref{hbound},
$p(I)\ge b-n+\nu(d-b)$.
Put $f=\min(h,n-h)$. If $h=f$, then $2D(f)\le d$, so
$D(f)\le d-b$ and $\nu(d-b)\ge f$. Using $w\le D(f)$ gives
\[
 p(I)-w\ge b-D(f)-(n-f).
\]
If $h=n-f$, use the first line of \eqref{hbound} and $w\le d-b$
to obtain the same inequality. In either case the second line of
\eqref{hbound} gives $p(I)-w\ge f(n-f)-(n-f)$.
Substitute in \eqref{loss} and use $\rho\le\ell$ to get \eqref{explicit}.
\end{proof}

For fixed $n$ we can maximize \eqref{explicit} using integer arithmetic.
For integers $A,M$ with $M>0$ the condition $(A-\sqrt B)/M\le k$
for an integer $k$ is equivalent to $A-kM\le\lfloor\sqrt B\rfloor$.
This permits an integer square root in the calculation of $b$.
The two branches of the maximum in $\Psi_n(b)$, after subtraction
of $n-f$, are
\[
 (f-1)(n-f),\qquad b-n-f(f-1)/2.
\]
The first increases and the second is nonincreasing on the indicated
integer range. It suffices to check the integers at the transition
$D(n)-D(n-f)\ge b$, including an endpoint if needed.

\subsection*{Use of AI tools}
The author used Codex (OpenAI) and Gemini (Google, via Antigravity CLI)
extensively to develop and check the proofs, write and run the verification
scripts, search the literature, and to draft and revise the
manuscript.\footnote{No Anthropic models or tools were used in this work.}
The author takes sole responsibility for the proofs, computations and
attribution of prior work.

\begin{thebibliography}{9}
\bibitem{uniform}
A. Marszałek, \emph{Tensor rank lower bounds for symmetric and patterned
matrix products}, preprint, version 2, 2026.
\doi{10.5281/zenodo.25739178}.

\bibitem{reed}
D. Reed, \emph{Bilinear upper bounds for the product of two symmetric
matrices in arbitrary dimension}, preprint, version 1.0.2, 2026.
\doi{10.5281/zenodo.25416458}.

\bibitem{reed-small}
D. Reed, \emph{Exact tensor rank and border rank of $3\times3$ symmetric
matrix multiplication across all fields and a general lower bound in
arbitrary dimension}, preprint, version 2.0.1, 2026.
\doi{10.5281/zenodo.25469924}.

\bibitem{shpilka}
A. Shpilka, \emph{Lower bounds for matrix product}, SIAM J. Comput.
\textbf{32} (2003), no.~5, 1185--1200.
\doi{10.1137/S0097539702405954}.
Lemma numbers follow \href{https://arxiv.org/abs/cs/0201001}{arXiv:cs/0201001}.

\bibitem{stapleton}
M. D. Stapleton, \emph{Exact bilinear rank
$R_{\F_4}(\mathsf{ss}_2)=5$ and the complete field-cardinality
classification of $2\times2$ symmetric matrix multiplication
($|F|\ge3\Rightarrow5$, $|F|=2\Rightarrow6$) in zero-dependency
Lean 4 core}, preprint, version 1.0.0, 2026.
\doi{10.5281/zenodo.24788424}.

\bibitem{openai}
OpenAI, \emph{The matrix multiplication exponent is nine fourths},
preprint, 24 November 2026.
\href{https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/intro.tex#L56-L61}{Corollary on geometric border rank}
and \href{https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/consequences.tex#L1-L25}{its proof}.
\end{thebibliography}
\end{document}
'''.encode('utf-8')

files['data/projections.json'] = decompress(b64decode(
    b'eNrtvduu5EiOJfreX7FRz1JDRrtIml8pOBIROyK6CuiuxmTlAIMe9L8fmbskI5eRJtOOiJzEnHyojHLffpGLZjRycXHxr//y'
    b'9vZ/tv+9vf3lH3/5H29heP3/f//6j3/77W/bE572Z/7z17//29//8enft+f+8s9/xl9+jemXT7/98z3GL95//vYt+rSkb7Nf'
    b'icK39+WX//mv/3z/29f/+Pqvv/3v3/6yf8Y///aJYsqf4Fxc6FOc5uje3Zpm93WhFMl9+RZochTeHX39Ok+f5pjo/UtM06dv'
    b'85ewrjGF5Vuk9fjEv//jy9/fv/5z+8i/TsObG95oePOP4+v+83/9+v71l/O3xLT/4bevv/7HL+yt+/uG7ee/xeFtHt6W7cO2'
    b'Z932hEvb/7an3PYcbV9C+dXby2l7PW2vpu15vz3nt8d+e73fngvb68L2XNheF/Ln5ue2zwjba+P2fNyej+d15st5Xsfz4Vu+'
    b'nr9u/3OP4a9+GPM/4fVPfD63vB6s24Ptn7+m/d/XH+f8x8f+ydtH0faX6fWG4xPLJ82vPzw/MH8EiY9KAz1fs7+Ent+Z/+um'
    b'16PtDr3+fX3mdrOej/K72RW8fsz+M17fPb4+/vVlr8sSvzAdFxSVX3NcpPhVNIRyt+DHHb/tea3nl49UXrPuv2Ma9p+1/6px'
    b'/1nj/ru0ixlbt3Nkv3cexB/re/zRmws3Yjys/LBv1lhWQih3/HWznrfDva7EvS7k+Q+V23HrEuBv56p+/e31pxH+dq6HhCv+'
    b'dYP26xr3C9uvq7qsKG95AvsIq61D+VB99RJfxElbYxH2j70TR7g3cD/4ZrHWnBer67ie1+UE5h/KxbFl2F5Vxzar17IflFu3'
    b'nCuWXvYQ26exbTx3PNVW9ceOZV91uSkDriprrcEapdff2PcG4TDmc7Fd/rhl4D/KV46N3Tc6dlttINj+tlMleRPj6Vb5Dy1u'
    b'T9m71uYDZ3yuUnVlOv6KqbrLpvMvlwcf5of6lPDlEvjPOlyAr5cxN99DfVx2z+lfqk/x0kmOjtvNs3srXKi562LjOo+Foewy'
    b'4l5sZlfBfXXX0eWay6W+weIno48duYVoEN7bPvnWoR2nHAuSWjdeu8fU3DhBOa1IeIJOL3FGHMJXvH514D/65YvDfnKFfW8H'
    b'4Ux2YwVjcaBDo/pS/UD1afu6e2HovjvuWF9sSSi7t1rjxTUrG8e+rUE74V+WJQycrh2hH+r9WP0O9plwqakOq6/38ajcPowI'
    b'xNLn+6IYPn/K80Pyf/97uMrJvJWTJZ9zsnX+FLf86j1+W78tnz9N06fFf/v86dsv//VbMylb6J2+fXkPfv2SQprj9O1TcN9o'
    b'Xt6nef7yidK3Ja40fYvr1/Tugv/01S3bG76taUvV5k+zkpSVzMpKypI3krKJZWRbCrZuGVhO8bbntvv+ysjWPSM7srGwZ2Tb'
    b'3/y0Z2U5I9ve7tc9K8ufuf3/uP3/mD98e33cXh9zZrY9n7bnEzUzMx60Dcpq42uxOqdGdau4Z9gwqnHDWIWbqxaEneGwH5Sj'
    b'dDRjcfStYg81dpt2ueIguQg7mEPh57ByTF/s/euIQ7GP8klKHFUdXWTGT9epD7pC5XLtgP46LfM8PTN8k1yyOqjAc6Xn/Wrf'
    b'+3ZaJNL4KnZpfHS5SeWWeS1Lam4pqhAPdR8dztoF83rqhAXBBXZjm58j32ZvHUwV1JzX699gpt0fXoE/Yu2J+JKlRRc/vbFK'
    b'ZiOhVxebgA3smMe6G1bMowfEVeyrhgP8DnfcPEjLxJ1TfV38efG604Kbq8+4hlrUs7UNVqobxYCK+AZVf8ysHm7qWXC9Pfxg'
    b'AmZJ+o+ldbA3gk2+k9uhtvRbvYdL4xd4FaDDlFjZOba7J23zIQiAUZX6ScoBzB76ess0j6KxAikh12c/+nmZZEdPPP94ejCx'
    b'psAKjdvPcR25m29l7zVIVpUKVN+IAJiZvCRMXtzk1Owl/fLr9qdf/quZoYT0Hj/nBCT5L9P6Zctq3t08vZNbltl/+bTOX+hT'
    b'2P63fvOf01c/TfGz/7ZGil/p6zT5b82y0SvZsPKUct1KogIFpHTUkI6kJZeSaE9ewp7AsLLSmcg4JZlJr4Qml5loZYkNyZLT'
    b'M8nJic/Ckh1eggp7GSqVUtSZCJ0lKZYUJSUxcjk5GnLO9pa216X8W7fXpe11aXtd2l43b6+bt9fN2+vm7XXz9ro5F9XyTdle'
    b'N2+vm7fXLdvrlu11y/a6ZXvdsr1u2V63bK9b8t3bXrdsr1u3163b69btdev2unV73bq9bs054fa6Nd/m532e2vW01EiCFIzD'
    b'HUn6ejqP8HID4UR/0uvB5qjXE3ZnsVHYN0rgx/t+2m970ufP2Z/erJof+n2PHW77dUVei739eZngdFLtWuAQ2b52/3E0m6Fu'
    b'ACTQeRnrhsOREasApMGAcYU7P9wb3JLd+dF0dZCdH3f+Vq3+dJxxxO4CCb+69NbSRrku6HXRDIVsrRqBGXKU8KhAxrMUwNbO'
    b'AeOSvnb2NeOUNdPMphjQz3DLWfna+lBJEke04t+FH37VaSgyylHY3dkXvi8B0rdqQUAUIweMF+W+sH/HkcWtcNnr+Tm48p9G'
    b'OPetdWALgOMVibJAc6x2Rn1il6V0lI+fvuSs0WvF7BNqJl4XSGpxfHn6ovX53/L+CGXDB0/AzJsosz5tS89aCji/LmgpADl8'
    b'8HqGIXRuiQf3i8tpJvlJYptS8YfPm7o0HO1aUILqCXd6BOZb11vuJUDs7OahUSNHcI0tgp4E/bUH/BEPgwfx155k1M/OM+Ha'
    b'H6bz+8ote3r4sdfFR+bpxU2p3Or3OVT60CE8K3DGaYNpQHrC7gRfN4QaZ51WMb5r3eOYIH/3uCC1nuJIq2vL7WVjNIpzriky'
    b'x4uCuneD9uH2jdAYOP5lFy8uiJh5ZsOxmbCB02BsN2F5G48p/JTEFhKVLyaxaJIdiR6Vvt2LkwhOo+QaaDBe0HaHsvdK5Cr2'
    b'8vP0fv1L56pzLL6l109gcefr34X5yo9swDSI2xYv7h4PNhvx2fhj/MlxDz7444zDgh3UqwzuEzv6jriKR/CtaDncCZqfZq6N'
    b'MUHENUO0L6J7GT758yQazzjK4CsAqNuM/EgePjK/ON1MK9y6OPCiPJZkLiB+uH0Wdp8AYmlLj8dTAj2OLYduuS5xBC3og4+7'
    b'RxfHxcrL/y9skypyWPE8IwZiJNes4oBZmGYdAZM8A4uRJ3mk1L/SsrwXRwBVPpFZs5h+gUJv7A/m6srHikenUmWpjnvLL7ej'
    b'AG96oQVOf7dnYSTpj0Od58m/it1nlaxkNEg1VisZcnLTawkViyBuhuI3YApxgugUQtL8AcF51PYG3x8J+telGrZvnLIDEh04'
    b'Ua0qtthbRZZbZeFBSx4J3im3q5J6TSz4UHGohdE4a7YG1q5I31dkVHNkPQV5dYmHFvyUTc+XJ3GcpX1l79FF6su2b2Zn35+V'
    b'4YoWa/hwNd7ERJZB+tDj82bpQY5VvtrWJfYzLe/pJADCg0KMmM785BLebN5yHnyt8rF2OxypFCBpdofcsVEGuaN2B2Ueo/lg'
    b'cDXCd44tBoCBtXFcseKFE8eQdNhoFPCWM+EthlWOJvjbcf0jJJ42oKWFy4KjMcnPTDJEOxfCKtwgL/kZQOTM6otoZMjBwbvr'
    b'+f1cGk32e+HFDtGCeBqul5eeJgOkwKvf4ny5PhWQ8dUoGts17vK9DfBy0jIGkcNwuwO45j6Iogk4SXOzc0fi8JOQwWjF3+tQ'
    b'pyMPnhuAO+U/K1kRh3GsHgeZ3PX8XPX2rm95Inl12oJY1fr6qm/8AGcLyaVj5iEFMbi++wF2C4mWOjuqUXAZ0hkxVYXioopS'
    b'Ugz6AwQoCWs2jbv+gdQICOYKt0ZB3RCWwhO7XLHujlggXQfWCAqdbsi3WDcKKsR7DKgJRLBzuNPaUfMZ1jkJ8Mlqu71wGy85'
    b'0MrD9EHbYRKoWPUOmbX6gv6FRwFwwu6yrgkQatzFHgxDLbbI04jmwVpQy+FeOTeohDgR4xW2ClZWEGnXgqvT/1GRtFpV3SRa'
    b'TIIa4+JqiVBTPECsgaX8QYas8pyD3kEFrSUSS4EDXnpdcmWfwu5xkgtulR/XC3ASAJzg55uIOq6exnoxvzsqbb+ExDML/Hpw'
    b'M/9QIOUw0ny3ouYv7uJDAG3d0OHPgwtvn4VhUAsSrXrEhctUKjMBmDO+KrbW9RmnpPtQIDVqVFCbquo2V4D4irCGfhicm3NV'
    b'06YnS+wZ0c5n5rvXL73I2vz+Q70kdojtxBPoo8GYCkGtk9TRRCd0cEJHAh2ZGeztWph5xtlH3C1A/ravuO0k6ihegxpqggFu'
    b'thEWGw/7m+H+eC8Gb7Iov7v49b1lL8vZjlpoUxeM67hHi1rgMOKlgT2I0eHKMyEuZQNhamJprMwgqAavQpf92VKhZAI0cbBg'
    b'rRWXhboqnJbfWnnMirT3FY7CSZr72EPBwMgszZUrzI8a1R1k0fKboGW4jIaLjLTUBM2SXDvUrrPa9m4crr/vqdo+TW9zV+8l'
    b'kXZYeJlFfnd4eCNSCBIeOxIKid4Q+n2BthwZQzIr2GfqqrIUrsLOaBddpiYAc+VIJmjqKQecijBq5zvLe6jupGIIn33rU4Ns'
    b'HgyyjRGu1jnhYbvAakiSiLsUG94MqB8iYrBAB+J7eVQdjp1xNnERjsGqmHOdweHRIT3tojh7NfB0brCa8763TOEHhetAUCNu'
    b'78fDpNMHYH8lpjLYUx9qeNDDJLEN1kHpIeH5i340idgRiI91jyZ3/lpgZFafvJpHdVSfPO4b8VAcdg3IxUFhV9b5S+yrVfTM'
    b'Brm5apCLeoPc/Muv258udBU/rd/itIT3KX0iev/2Pi1fXCD35eun+OWd1vnztFL6PH97d/OneQ5T/BKm1btPycf3r5+/9DTI'
    b'DW/J7JGLf/bI/cF75IZnI+P2n3yrp3yvp3yzp3y3p3y7p3y/p3zDp/yOl2nyO57GeVrnaZ6nfZ4GelroaaJsI5eN5OhpzfyO'
    b'bCeXDeWypVw2lcu2ctlYLlvL+aeuS36Hfy6A/I5sMpdt5rLRXLaay2Zz2W4uG86Fp0Bnfkd4rpn8jmw9l83nsv1cNqDLFnTx'
    b'ojvQMXbPEe0w6OY8ck4waCTW77N3/xx9BKvl+wM2IouHgTVC7QG07q0rnQlJd3eaDoVAZgXy7GUvjFL7JSOyjCDXUqg/smLQ'
    b'DFE5JhWOqOiotQijuAOh4kDDqsMWEROAqrygcdX32xjt9G4QvTpOpfuf5RybyxyGgsfnx44D9K9LEET58DJdWAZLSqCQh5yU'
    b'2Ds+YU8rII73r8XPm9iOm+RZIveQL0O2HbyQqu6qekWxPqPjz3vMud+3MNm8AK1KxXtIqt4Lgw0wVsRVM4c8sH9f1ep0e1AC'
    b'0RvGZpTM3AC2F8gj42yNUMpR7+n+YWHfIsfD12eG/UPDsSYWSweDknJX+QrRLS8vnYB4H3mAxaj+xEoLx1qYT4/qDo/6XBKv'
    b'63aDobtWqk6cnu+Aw9xcDT9mFQDhyUmBD8F4Ot2QFrk6XE3n5kqDxJf2Qyi4oVeiCrDl8w5URq45+Ezs1sfTKMLRzLqjYdxn'
    b'9Rse5TSuX1b5mf2Y8Le8Db0W2BPf6XA64latartBOW6ap434FbzB/hDpJJFm7ZHISdjZD79Wj4zj3uE4WUjzMrR/He0ogeVI'
    b'onnwHL8rMPCXQxzr0HRz4nc8v6icdGrenwRQBDs9mVl3HZSgBlGDD4zxR7UO2YY4AyjA/xYVJXZnRMMiD45f2OHm4dx3C4bU'
    b'ueNJh+dWWaxbzFoG11wtxjf7wGgQdNXyI0WRsNEyrynviH4QSSCVDf4NETZxJ4rqOijm7jfjIP34183YFwK1N7TwEVAcMoJO'
    b'YeM+9TksenjlkzvktYKC3y2dLHPQVmgerGH4gecrX8BQ2IFaY1WNU4v+pzc5dnPjGCNsM8Y20KVqT+FXEM7jave7ZKVZYZCS'
    b'EY6nppyfc2wifyHSWPIy0jb+yDpcXkFLKnX2XQ9iV7k5nfvrpXA7W2fU0UA2KtMl4GytkkEG3h1enUgacr3qIJV81jM55hTC'
    b'BoM13eagpsKzaIb/aYAsYNTWXwlIbrvtoz8cWzHPfQntTofLg4x5j0r2c4tExuzM+3YGcYlHJur5qaQ2LD3U4lunnHAzSrQp'
    b'Cd+PcPZlISpndStV535BwCQzJI5VpH83F5RRg5ESLgbdfRBHvcQsNNTkoPvZx7pSvgVabLLWNCmOHKOwCa4nXXqkJH9IENHm'
    b'UQnbbyINZpBapWpszcMKT+oKP0yiiXIlVWWzWtHm2WeIMoyazzkTSdMDCYiIh/5uIIVUiIkbhP4iy1f4FNSxV9jr2uiK8x8C'
    b'Uq53ywI9cNAHGpEq0Hteyt1+rCvS7uuZ0yU9p/PSk073kYI4dLG/kkrLViL4qLX4fDx6xEybL5VFI9nLXT1bcSbjU/K78BPD'
    b'3Z0vsiNhqlyM4F2hxkeF6sNheuJrelpfibiuOql4NvJlyG7VCMe4tBC1iBvyHV+USPuC7o59piZA1JMIoVdKiMIUsGIyO0yi'
    b'plNdke1XCAFI9+jlDDpbLu0UId6KaUkcP1eoMDv9kg3eukEflKZoC3QhlBxHLERjQ8AYoi03aGN9RPSjh0nTIC+GWZylbRCW'
    b'NBI3Gqp6jtEMqZH07DRDnofBq7pmErFBmRvpPYMZE4n9IsiQAcERtlEYsbeVRzrgnp63g0TFts4PCVIVKEEZtGzHVlWlMSOc'
    b'xd3Is9CVRhlvq26zt5wEb/s5haTFLlkUZVqnN7pMar8KUSWjKFUJ+6uFJlDMjonA1vBd+DGCB7kUFv5IaJT+EBHSHowEdxUv'
    b'Ldp4AVMKSp9pcfVzgKj2QxgN3FwGxV8nO7dQlxKw+J4oxBeQjzEKwjkqK4ohrNBCgTGIBi+WoHKxmevE9i08QadPGO14eeyt'
    b'JXLiSJK1ArcO9wgEe0xreobL8mQFlTYQcGUATEdF+dhz0Worq9YkyxlLHDnKk3mRXv1agDigWInxM0lv2xmbpczSOmMjqMeS'
    b'SPLIlwDOmaFo0aIJhNd4zbHeVzNfnwa1R1kAU61fAwQx5+TFydpEI9xjvh9GHg2VhpBIyQX0rmevbtBaTIwwPX4ktv9Z+1Zp'
    b'galG+skWncmCepEPpjrsqb+MQQyQqsNPuhN+ng61NZasnmqrD2xabBKgco7av6x4narFwvZ1HU6O/dzQklTmdf3FaMxXf9t1'
    b'yhNURt6I8K+qaae1MBjatxCBexs7dg0tI18331VRh+fBwnoUciQLw90t1C0XcTxAQmooxjTbbodkwpwASImIx8CRaLD2FI5N'
    b'YoxOa47go109x1ZnqJks9vkRUPNNaZWCgQnJkD7QXdrcC4CVn0daRmKMB6pvDun5TEcG8yNzFjW2U86PqsuEuw/qhA49hDBB'
    b'PuZRWSEzOlvqLUnGdkkHZjhmO3EGBZSqKwfixF7NEoEWKgpox6abU+fOjxXkIqsPM+uo3MOItkgcNnIp8/LsNsVR5ZA6Ta7u'
    b'p1BJSZnTaQotQMNnT8BXVttqnkwKmRnAyeu74X8k/4d8PY3+A+A5pMzqrl2vZ9ws2NMq2w9apBSJ36kqtxe1nAN/jW2+fAtW'
    b'l7MQ+nDIsgQ0BDnitChnd6JKAoqdc6q8uRMqpmZY9TBFRGw6oT0CmTQhE/5Yx6WqfXgycCEmOiCbwJHY0FuJxkk6zp7/cBFW'
    b'q3Jgy4/JA/rRVpiabvIqbTYmAgO6h60aqaoBAcspZnClcEiNAvqtHSmb5Ge7PkFVhwBmtc7XnMfeJFfnUtAF2eJY8Z21hu4V'
    b'HoyKZTU0Nn2Eihsures6rCsaJUrWwpH0i8nq9ZwspfLHMrHYysQ+BIpDHItxLoezSo/a3B7S8EDR2GkPIGVoYwEnVEv5VxWn'
    b'pXr8nYiFaEuyO31QDcvEonoom3B3OoCkHlChinotaKGijzG5Ii9c1vJhhKFAv6PMd0REyqqP87UORRgU9qckvDpNh/UqzNDv'
    b'sxfNryMUbTjP8aJmY6aa7ZpNArQZ6EpQxJvNgJbUMVYJRZUsadqgn9C9qJnwTxV5prRI2MUNvevTJkuQrrpktLp5Y66pHVSS'
    b'UcZdb8HRvtEYmLQR5Utj3rmWHvb89rkhgl+3Eo2q+xDeA9Q3bviLeKv9l5OqyBLYkU1lCge4WVNb1E4nLFL7Vq16+o4mfIWe'
    b'B+y89kHTZOc5ndfdcudG/oCDMqNeFZ8+HHaloZuA0UW9+ONxLvShimuNXyIawcAHk3c3q9L6jXhTDW/up3xiLj277gDyVhV5'
    b'4Gohru1wUy5KmXG1O5eU8RGgVOQuAf9YCQQmLrHGIA23yjigORtEov2I/k/DvcRvgo7DCQ+2B7yI+xP+VVeZstAMxfq2bDS5'
    b'/ESOMD4UMSnZ3Ssw8Vv6TGTrM9GFPtP7p/Dt65d1eV8/zd/eP8/+8/L+nuZlmcP0afpCy7SkiWY/09dp8uQ/f4tfP63rsqSv'
    b'X7b/F79Xn4n+1Gf6U5/pj6nPlP/jmiJNC9Q8CI/eBwYhEoslFQ2Bpj3tmCoZHGcbj1okkKo5k5ACjQBu6IclWShf3azLXSZG'
    b'ekpOPl58kTOk/EIl7HsFhfJouKqIIyfDbI1UccWkk9icLnHJ4mDQ2FXbB2YIyao7JlorgSUtAcxrsR3oWACo+xZx6//63dBJ'
    b'wq1bs1jdoQkHcjTGWmJeY6wwntAYaHSLP8dzSkVZWzRhlFAYAvDRKVzcZBckKoEHfeylSYQxGzd5FzZSF8SUl8Vu2oEiidFP'
    b'b88lrpp+LTTiIVveJNS1VrXcUdGzbdySVIevDw5pyeoROyiEA3gVL1VuF3I46mmZjIjReW54dVpMfYo0O/1YWUSq5BEkJAH0'
    b'XyUH+bLT3RalM1xWx/FoCtq9DkupJqgORGYYc+9h+ZOYyM25xwYvTSEL2x+glXRPhggX2Si99cRvfxmzADUH+mlMqEYrouyA'
    b'V9awvlOkVgtLLg/o/fXvFVWPl4mtOSesm22EdrYrsqU3pvYknClTNSRARDvZuItOdHLawBAYnJgOaRhl4xLXBznu5ks0pvzu'
    b'0EsUGRXd52AEMuvwYYLICtzSoIF9sHdK2EGaX7kUFdWaj/RyNtX1ZZXo3TMJmC6iQBn2aYGe3bP70EIlhbSmd3zdT4Z6+pQb'
    b'uLAmfsVfHhscvNawo7rWdVFbYdkiyXo4n1Va+5aiDvgKO1gxeCzUoQ+LSfnu3z/aN0Bi4SRL8TxNJrVCO9LVvLkFFYlwEZE2'
    b'Z4SuWO51CU3789rTrH9/YRc/24yFnYwZ9YGODVKl3OKHWEhpwxkvdXgT6r/IH+4xqFWG8Eb9IqN+kSx3Ej1Da6ORkWs0jair'
    b'KPL21Gxjxr7punqlhY3VTxBkGcYoEXc93OG6ci+Ea0CWYD/MdG2rEDSZa6Db02zJ+a5EwJsFsrJbCS+xCnVWK9JpJvYX2n3f'
    b'V152Ir5Xu4O0MfRNqWtgr3/0tl/OqJ+RhAhk9H4QBlfWpXOUyev12VofpgFcj+Dj+oaziIbTqKSLq5ofwBmrPbb5HmNcQ54a'
    b'jPHe0KpffmIsO6BPY0YbGlUdtMZcwarkrmKa1Syyy1j3h3ZiL2KanxBRM6OJRtIlxafv7910AUK3IXmgjTTa66fhMlzv6sNB'
    b'YOkHIUoW9Hu9oZV7dw+5v94TM4xCvuDrq+COwsriSp7VuawAPzKEKbA/tHPLbu5Kuf9+UWAZgBHtLrRjq3l9PSny0gzqPxTN'
    b'a03ymAtNSjbZWUGwJf+X/uX7MCjUXYkZXWqi3L9tc6XjlerEWfX7rN34Cs0oq0/lq/Ox8M6pA8cqnaPv9jletjmCFowY22hL'
    b'LFj+HZGgVNUjPgoMsTJIuJgs25IvGxURb8L59u5ir34UUqqaZlZMGWloRVQNBYc0YBs7Gy5pNbPT3i0LQxLI/ppr/R5rqGu/'
    b'w2kp/4jlCbPogzWzFoR9mwNHCm1eHlY6A7CWaK+To8DHjIjY8WYdqJ7fpEy7cHKshkkKuGCx1u1BPQGQROfu7w+tLlrrMsZB'
    b'bd00B6CQFkGmtiqIQMD72xevEIjv83+hsSbK77yhC81nI5X4iKwmmDT0NANoQdDcNeynITgZ7zgQrZugbdJbOi+G6uoV9eV+'
    b'7cMZfeVQciQ4qUna31v2ZzOx9BBBTtS15Hf5eXNrXEA/T8xXx7pxoAcjUpsUGSXod7u6FJkxgXqfxRW8Fi82Nfw6b03i0EdD'
    b'MqHJ2vqApzZUoEazR/ShvKsnX/qBtcSEjYCzym1rl10Q7L6gxZjEJpl6r4NaC5ZLh3DpaMedHBazQmRgj1U2ptwodUY3NNhB'
    b'1YibbtihkAFkFugrME4llTRHiBQRBIDmSDJO6CAQaNq0fSjCNU1G4FDL0Ffd5AOQvj+ZUnXJYKKbOF5ma/7G2VtP7dtSzSbU'
    b'tZHuUg0j9maZw88VkQdong96i4pnUgsvY3red/nKrwLD/SNOpiN10h4hJcTI0C5oYZPM+KKu1HrCZ8tFTqVwvuXjGwlLDV9H'
    b'WNF75fxsvU4/VTZDxnJsKmI6Z/IoI2ACj6yU0YLcJTSVcfoAZ7pT72ByiT/lgMfoQkF3hp8W+Fai6+6DZFbqZbF2CLQn7COU'
    b'qS9NJrQJ1RR+iLHjSlFXPo4pdjzZ0yd/6tSjYLJ8K62UqosWpFJ0upGplGJNrG2UPmGR9HCfqLGab3CixEq6prlAD/mo9lvM'
    b'H6AG1SQmca9s3bNFZlWzKjeJ+jyXFQ7/wTj6apKJxAlkyiy/SQtYhezMcw+Z8w29FAFRdYJvZZQ8BKqmz7DP7E8KnbzE2MPZ'
    b'oBszT2yM90YxyRh9XJ94r93PZ8GsjXYArnI6KjKnkHSSNWv0WnF/vsndvz1Nw5jNd5/W8IfMqD7Ws+UgaVRqPKRAQhHaStR0'
    b'Wc5X1L+4r6r0YIIH/UypH0eRYmujPo6rfKgqeasEox8AvUxD1edp3iHS5Kz6QgXnLqo1j5+opeWmbrdgKB3w8+DU5mfjRus5'
    b'YyYzUGK3qIbkVQWsj+R42Bmtz65TTmrUsu7tZjQl0kC4O2mzadPVWKJr0Sm1EuVABF3zNKT2i/bKTnEWnzx3v5sGXdGek63g'
    b'lYZWCzGpEtt9s7FfOTjNf5Q+4xsNxrN5Zl2fGSu2+k9GaeK46BaXpR2gW33uffF6X04h4EEQHMK9XAQ5x36CVoWV1poM0agc'
    b'8DYNI7tnYj6qoK1M4tNAhshPD9uYZN42arJKGoN3BNHnlmfuxETpo2oAXcPI7BZ2pGzMoPWoSvdF0LQaW2vMRnbjbe7aPZWE'
    b'/o6jtUKqpHJzGpyGAnk+5CY2+z2upt30CvvePDtx8OAPU+iohhV2zdwKIjxXFLYGPfyfLpq3oMvNtr1nyN8yGK2ssqHstLUK'
    b'ZSsDdKEc3kKypvYsR4uEFrvIRFrviMzTpCD7GVp7tchp1E407a6W2yVk2C+3FGF+QGIkQwlrqdW7ETOc47RrxI0mFb45Zkbo'
    b'AKBDv6B/tSKFunNZK3RVIUMfOeaiBbafL///AFH+5xHkL0/7sbMTuh/Pin+8Nh3epdySMW56ihscclMS2FQEHmvF3Bswxg0G'
    b'Uv/wVWOjtOlCy51oyjpKG1WzUM2EFFU4TpwkVgE+4MxLQfp1+EBH4XTrR3ujpjHKkNEZYUR1baRdG1ZcKx9ekxCtaJQuo1HC'
    b'nS2qXpX/lpPD64k7NgMfh0mwE5euQ4EGtk5qkYtUHIJs/MF3emUa1Imr6k5Lg65pooPiYs6q3XDBqle/a5WyHvmtbLd6eFKX'
    b'+APE6AZwNbZCFjyMLQiYu/NK9Fac+87SlhmqwcyzRgNSdekas3wnwB1X3YPJfolYxR1mue/RK9B7/nZTQHdBAV3aLlMT0F1+'
    b'+XX704WA7pevkfz8Htf4aY70vrpv75/oq/v0eY0pzO7Lt/nT57hu//kS45cwhffw6X15//o5TDR9+fT1U5+A7vA2Wxq65er/'
    b'1ND9U0P3j6ihOzx1nrf/5HfE5zLL78iGdNmSLpvSZVu6bEyXremyOV22p8sGdem5MvM7sk1dNqrLVnXZrC7b1WXDumxZl03r'
    b'sm3d/FzM+R3ZvC7b12UDu2xhl03sso1dNrLLVnbZzG55rv/8jmxpl03tsq1dNrbL1nbZ3C7b22WDu2xxtz63zHPP5E2TbU7Z'
    b'5pRtTtnmlG1O2eaUbU7Z5pRtTu65zfI7ss0p25yyzSnbnLLNKducss3JrU1dYq+osnhV1RLFigKEcy8Ca9zxqOkMXIhlq0AI'
    b'Y0eglwHf3mwCGSqHI3URDx9A36480aiVd4+diAqjonBDD+wEuLGvF8f9xYkuyd0NlUQtRS5o46LcGJIzgkntnQjnlY+mrKtn'
    b'+JfUhDslI2VxVYLHR+A522LLUtuel1ce4lUybsLXRYErh0no+r5qK9FbmgnJmCpY59dVXCSRFFH5xKXoj6Q4+gZyXr5YmVi9'
    b'VKPbjZxYJh1Q6zhSWnGZ8WStBtlsQlrh0u7pTQrnbAWiJu9hrZSRXV9jish3VzFoIdrr+VzIAgsyOr6MusxshOpYkCzXcjaJ'
    b'Di/bbyvOGqVsUn7URmheSpmA8yDWohC+eP5+jfTgcMXyeP5iHKkiniimCFVJ8qrroyGsaK+858b2pWYeX8s+RuOXPZT9bmx3'
    b'NUWbK21ZKZI2insVkumWkeDisca8SpjgelmLs4gnUAtry+TeehqEkN7rZfGAG8PdwwqbYWZelalWZpUr7sfGOS5UHxsqPoA1'
    b'XBTeu/Y1JVKBk3l/QZrsJhZeYfJnnX4vKnkmwb3duKgQdJ5hUSWEoURJOtuknrS3h0fdy+IsmZe+qNIIQaL+QN4qa3snGze8'
    b'63UHi4oYFe600I3A4zOeJN8g1QZHxLC2f147Jr5uYTzwpJ0/FpSduOpz0JZBaRJh56pn5+rvc54OQsW0KV8YlEZYO7rCcUow'
    b'IHu0Zl+e9+j47LlSCXB19Uj7rCoSXYcGsmdECKSoI0Alhl+bvU08woz2AEKlJbxVHQpD3U5ytrX2JToRbrWUxgWy3blHzPl/'
    b'tbzkyGIyIoUcyBs2F7nUk72/gt58FaoBpPEsaOr6BEYGJnOPMMB99KxCEPdzIi6H/9/d/+sY0Bo1YPLOzKp6D/XvkLt4sSyC'
    b'4xMY9HnDQbZczFJLKKbzp5ghgCvHhHgsS7mHa/SmUm5JFtcT5SYTb1/lGbzsqTzYsbXCMdasgtE/YPC5Z5X+COj1PN+p3Y9e'
    b'U6l1Qad9PtojJauWuDCAAPDYEXrFZA+oM3CW6vl2XtrO9WKTp1Ap+NmgEL9FTYWPpvxOk+nEdT+k1q0Q5TcK1qQp0bX8XzlX'
    b'vH6uSMbV67b5q3qSh2Xg9zsaTcrHXuhiQ6RGSfoY9zDs+eXRHb6mpBVP57W74bGKw59+eDTicdnXb0zhMXieSIO8So8pDh34'
    b'lurDCzYWJXbW6cCEUjVKQnk1dHZDK3Jez7ODGCJp3X9nm8FJUNGxPfWQf2b5cLoYmAWMUBQoMnm7Y1XNlCsas2At/S2p08Ep'
    b'MHgp9Y9Exl/V82A3fWIcf0FoSbdiy8kI1RrLlkehj0oHHGPLheVWdszHlEUKs2LCqSSaq/t9QzwuXKntUV8Pbh775eR1ZaLD'
    b'rL4H/hzVQczGgXncMq/PIzDR6ddW2N1/1DnfR3jk+8Oj11nRk6HvZ2I8HGGJc5u+SnNSQZ708wBZora6OKTETTgLvEIt/5S3'
    b'qru+QqoniPNb+5TdgOsZXGRPiEGO6c04hwQ8qbfRTOAm6waNnugQ6xQSTymIpc4tYdHpCk8c9j8WkhqmL1DqmrDU5WXLsQVR'
    b'PljEAlOZRq0v/qrGQWroPorY3Vo/q9VGVu5NkmdmEplmMptdyn2Zb4Y5r/jvhwc4Z+42D9/rQ1SFBmw7rqi/V2hss7h3Xav2'
    b'cuCdVN09Alqv36H5DN+9FbY3ZkDWwQf3Zzvq+IQ5occiZJ7sPcjaEc7pmeAutT3mCbJ4K+4ULThdGYOYVzwNikTrRX2yJwoL'
    b'GkpwFBIWTcr2QJ79dCk4VM+crouwfCTEcQakc8Qg6fL5ZNUQRWb1aP3hj4vrUPM28ttWY2IMHzQi3MWKaK1RNTqKun9/Ry3d'
    b'G/gKjw5rC3uWQs5Djwf1pdZUhI08C69mTC2Kt/Lcc++gYpqUlrVVzCWaoRFUaRgnHSwBmbeaysOwU61USMrQpNKHTVIi0AQH'
    b'CcWAFMUNDVqarJZ5BR9a1EYfXqZSfloNPJKBO8pepivpD1RUOm+WjZ12pluhWUN3erHeeSEAqLeerqJklaQ42J7mxEnvXO0G'
    b'cGeJTFa/Ymz9jEafuxmZUzU7oA5q/Lk/yYbmHnzbyyhYsUArBOCERAY2s+l4suObYZ4k0B2yPOqslKE0dQSmE/Lgb7tA10ky'
    b'Go6C9RGejkfOu8epO+423httZW2+a14dtLUiDKIt/sIBiDc5AFHZwT+UEHABLJgMgKiMZWKdeEvd5AhnXEsLgRRKDPaMeBGA'
    b'jV4KvEbZpCzb0Xbca7OqF4hPOWXN81XH7Hh9W/AfYHgYCEeXU8QUZKMAdUkPC0qCMHUK68xKJZEqwxkxU1hhvLkbLpRpKmYD'
    b'Uh+gP7Y1TCZoDpJTmNjiMC7J7+ADaUVoetUfaWabZv+xns2zrhLCYzgKNRJBvxexyT5QuZOmxonl2eQ/nkqGtdSM7ChSkM1f'
    b'OdHMqG6eVby4+y0IcWwAIvWk8vo3kPgD6UzAjnICDbW+grc163msFFgwexXV8B9yjgKqf7bgtKwDkmnLp5DCuBGb3kg7pSyG'
    b'Nu6gDZanq0nl+kywHiKwxLtm/ftlkxrG01JFzyB/S5eUTGUTChJoSDWVU8U7FuYm9bjVA1kp1Pgq8BK0FyuvDctF8AaKyRoT'
    b'Ury4PYbgLor0qOlzDSr1GGo5KAyh7PnOT1/urPRQaChTE4SvcvZR/2751efBRM4sn4OqMk89GO1LV5NvQ1dYVccD2HMgDJKA'
    b'M68Q+b6JzNIkA1e3IEjvTrjX4tl3UpnBJdzKJzkeYI2lwiq40oR1MY4q9mWFVm3A6RXcB6gxXLRf2zoMalu2wpssdeuqHRkT'
    b'bu3QvIAYxlB7cDSeuF1VJMJg6RK1OgxjXQAAOlkrz+NGJLNZO0j8la7x1yPc9rjlTkXqs6dahNfhgpPYzJLVo26+R0WT9awY'
    b'TTpdGbvGWfpOkQcrKgCoU6pJvume9YjwgxKSV50GddrBb8iO0tLZiO9fX+hl/T29MgCvU6X8AYi+HKRvclYZPlWqTi3WsaB2'
    b'NVIZoaoxqmjr2G6dHC/4VyvQVtehzfNbZRpPiKOOFj7RLrqBW6nkGmBjauW379pUH9tNBXqiSln0gERioVqQ4K/qpalWO2pU'
    b'5MIZAeMWT7/Ri4ote6MM1dote+3NTpoPOoMMHbrTOmXNCJfUcaL1uU7qFKxm04a1kf1gdXAUxH0COALjzsbuw7xplBLRTslW'
    b'dbFNp7bRxYK0NJRHGw1ofXrpTQGpXhn/BivP8H6+JRJmdJVLepbOzqrbDEySbtiRkWNRF57W2CZqeU7U2h1dlN3uNrd0bHJ8'
    b'LSdDtZUVes2tkrzv6Rg2Ud6R2usOFXe7uJsF3eqEtTQJIxQh1XNeamAut0hvjkkT6dIBVVeMlk4zAJGcquHIQ15OaJHddJe0'
    b'loSlJVHLWySmEla7IWKFWryHcR6GuzgY/EmtWAW1dbDamK8tp5DrMUDdm1StOBX/XIWrfAcdxf8G5gPNlCwGxQlilm31HFAk'
    b'QhKQX/kxUWGSzImRwVlWmkV6j4vv6xm5DEir7yV9sFQff9i3RMe6GcSIcY73OMSdLbBPw3mrkfc7OvnOIpRbsQhFkttpM9MY'
    b'6BbwiQgQgKkerWQrzU6iZsPA/EPYHnLiI8hQ84Z4rsdviATbwdmHY7Nyu04xTxPkrMkhaVBHJRUp6IttgU6LqQ9gy2PLm52x'
    b'BB8A+orCDhmlXT2fmPJAOomfJJvAKv1qNvoz6MymZJe/sK0blfrccM91kwS7SFW2BU5aB7JfbbpqW3pJ/E3ud09eoLHyrn5K'
    b'Gj7aYtKDvLYbTMZ2hwn0FlrjEvQOE+gvHGWD4Xeqv4SKDyLwTTpTd89aEWPdVm0eK2djnMlDOCvxdsDLENljCzVEEoyBciuU'
    b'a47qNM5V1YmmRgVHYgrekPmySBqrWW1h9D6FIVjLm7dz7tCSOAKFo8Uk/eiNmlUfQxtwkMO+Io5YwVorIXZTB/qrYIS1V6NX'
    b'KSJHFAdUkHkQC1JwjRlJuuwysvInUqKEUnwUxc7Wud6FqYAAtChr4dlPJy9kv5kgssOIVVp3TdVkTlB6l7WUSaJj2kKr60ME'
    b'IaiXaZ235z1qBLxKiqe9WBMfmyMl7oXCdZ2TUisnXTQSz2VuKvrGxkpvGflngmam8ZNcHz2pi9fgGcq+j9h4ZUPsN5JhbEaZ'
    b'cRIV8BJPPT+LjMMEFYuBrZC0IThVMHutXcmA32VoB62qMqWmvqzRVM+lBtQTumx9QB7iCh0Wk2zAblQPeHMA56GtoAAVr8iB'
    b'pCfrGoXLkgmioSO/KHPtQ6uVnkGRSR1d6qvRIXLAoJ5U8PaNhLqHEg6oaGenv+ygiK3gB1ZsVJIHyI1MgZ9GrPopqjNLX+vd'
    b'HXnY1jl1AGMz+gky/ISzeaU1j1ZK/jlD8k8jKTLstKkix+O2Ls6iHra1O1lF2GywGwLI0YZOOdrjYIpDkw6u6s02aQKxlm81'
    b'hKGUCh6XBjVbv1wDyb0qC0fBPnbxWkwKC4NYOQQC9NlXPVn9xloawDUvYzLh5YZ48UN0qo59IhzF2UCf7yJdTb/8JjqtKls/'
    b'MrRZbgyjzSaaZ3Elb60IMLUcWfzZetdnZBPtdHaum1Al8jTJ71/aUjQ2RkItftp86yx2moPWV4EfMOJE6Yd2fYg+Vh9qiS4Z'
    b'TmWt+6nUY+hE0qaLKt9DgCHyfuIoQkWSVRTw+qDlGjWX+ugj5zGWxWbLvWKi6GXBOFYTPrVpxB+Qal1r9vVDeVpv055kmSfp'
    b'fVSh2UfVKrmoPDAoFczQ0hIvNUBFsxRM2g6QBJ2vaXVdGItGIT4/5B8hM2mrAY86oceAU0krLFwxyQn1mlXYTatxVSEuCMhb'
    b'4o0G6bzVM6jNwaV1UFIBruqYBOx7wllknHWyRt+jhh5aeb4bVGX+RqGfNZ1iWyqQy5bz9CYGrp0HomuEnB1zEKrw1OpMYMMQ'
    b'DkKQHV7KZf+KUEiDmDWwBAW1XQPUqOL0YCyUqaI4CyIRqSeQ6IxzSreflYzWLXAm71A9CXjehVITV7eby7LrN7iUFsHhgXa7'
    b'pDpcnf5iyjdDh0kViuWygAaiUvVpLzAr3oXBXQmUrLjb5PS0tdQ0xIka6pAZYEh9z2l4wLVCVVdJTdbMoAp2rg6yk66oZja8'
    b'olPT7IwAeVbowywwYvmg/fbuGuR4W+zfBTELWbkGO77Ti6V9szIkn0AnMyFOWA3XdFFtBWqEI9CwMOrauOoQgDTUenXNCGJW'
    b'drO+5wqYMsFjLzxLtN36Ge+uUPiOXD32KGH5pso9oCkPOR7yyK+UlhDu0lbdpa1iRPE8NFWvtGGlZTSIwxNHUeOWYpqDqApU'
    b'QCzBKHtIvUlHXkFjKQ3WCZzgpbO0tayhW/jY1UwquRu70TAZVk72SnXQ9efkzPZjpXp7VzcECrnuvYRNWntadzniS1ZVC/F4'
    b'PNsHK/IpZyhV+CsCAUbftFbRON+fxDf6jemYmx2s6Zje/fJfvzXHY7rPn7/R/D776f3b/C19mdwav72nry58/jR/m9/9tH76'
    b'/PXzp69fPn0O39bkXZjmT3F1n7d/vqQfMB7zvPw/x2P+OR7zz/GY//8Yjzk8x+Ju/3nuzPyO5958bs7n7nxuz+f+fG7QbHPy'
    b'U3Oq5sSOyPPfCqTBSE2RmRXtO3N7vOPl1JwPDc0ZoQZNGvSbRF5Sop0yr1oB0yYxB/wM9s7ESJvexmgUlf6EkeTO1X1esbN3'
    b'laTCWU1BTo4XzttkDxXzsAyBkV/x8VTR3qyPWvVPXOFzS1ChwZiM8slaoOBxVf6Kg/VRbtI/0k3wyUdAs9b1JUuitWqfakiw'
    b'gmyPmXnBMoWHRybGKfMXSn52L6JGL+5UkBhtLT/JrYF8PA5qCd6g+45tsVt1jGebVX/G+TXa3VBpN1rOHl1K7hzmixYkLkh4'
    b'kEjsX3n62nQB0nKIVT4tEbCOgU8CoeZoD6qYi05Mq5lcK/9j2R+pBDgf0QkmNuvd1Gi0ow5HQ32jTY7QXnt09oWGnBEH+AvD'
    b'7+LPRAJg5njpHdXFUev5vOjot7QOLideWpJM+miM9p2wKiHVeNrWaK4RZ3OJN5/9vaRC3xwv5wI4ICchLposNiNCCaM6DfJS'
    b'4sQJaV5GdMH4rEVGmCW1wBBt0DoroWlaqQqPIE3nK4VhbZZO0sDEiq0bhnsOxeITqY6l6ic94q25njf0oYugD1xMJatxiGLE'
    b's8nDXMH3rip8x9XVw5qjLc5BoLzcFGGy5JevAfuxg52n3qHmHWAf7AU3jnc96OgYI1EiPOZlSDVfBLAPkxkGcVHfCFOdEHzZ'
    b'HaxmZcaUGm+fjuAYQEMrLOz0u6hG81PaiHvqV8lca76k9eiBRDtyKF/jeCOQ1LuwT1JmbvmQnx4tD88+AB7LmSM6+TAMakWO'
    b'F7C0ghy/QQ+ljhmVnEhlGC2wbepSaOMkcSiKbObsep0VOCqtaujcyrWMlknbOTd9c9RFyDElqgqBUUbSrtEv1eTijD3O4ap6'
    b'oihBKlnXKIMbP2iP4ZjUXWeqGnvF49N1pgYUQTIfJzmFq8XJUjvTuQ7FtdaS1ug6D63KlDlSpnBDoG8+DjCdpJNcAj+vxSm5'
    b'FOUaFdG2S1Eu6HRn/6qOERT/UWYnchaPfgejPkFAaBv4D4h5yt9vpaDNLdUQx6/HB1aaBwcJ6xSlMQOaZTBoNEGw1hYT3lpR'
    b'ZLyaz2V0NF0xgq6pQEBQXfWJGZr4vwSsRIDSgna5AORoECpGVQTyehCgSqxQaXheh9cWaFC21FJk+XYEzEjETtHsi0gSHFUe'
    b'HpZQty4IYeNcuGM8BZlBFXAIakqBxSi4mCwR5YLwHUqg37EQ/vALoOE/eKzW6KETzDQDaKj67hJi+LOAJPSuDIuLRbrgxj3F'
    b'McdZEHWD3agKf98W0bAQTb39Kzh7f8mVgy1jrfEvq9KS9tCeb8TvfrB9bUcYn1SR+ApqDIqGoL7CmOQzTjUT/UFnTFSNl+MY'
    b'JAq+Cp0hFBjSzKzdF1TrkyPUpW6JqVdiSS42YcoRpEpGG7c0xiQW1R4oQdicKPYZBJ/ha5iqkyVfqhpO9oW5RqoV7IFPEv/1'
    b'U6ugAhpxhdy+g05HbKEdaQyulCHoORBVnRcalLmYFWsUBvqOdntiVe0sD7lOgu7CPWLGaz1SzEaOe4KzFoAsxOh5MFk27jyA'
    b'oqgGrQEqnyBD5NxVq/jnKjZD1fcW5cm8NnRJZdsQzYO9Cla59iu1zDgPZmXNJjtfjx9vT5OXCmrOlhvRdf0BlpASptDnpiRS'
    b'tc7+uUKC3ehaKWrw3oIrJY2zHgM8SiEVxu3hGltbjgpUWnCPDyFdDGa86NvdlyLrnzXrTFhfqupNsZqi7i61YsfGghobcdJ8'
    b'iV3DFlC/Dzu3RxO6WmBALjw+P0Nt5IPc5mroz/gBATgBLMqvkVpXkIdgaAmyaELCPVyNvhvl7DtVVEop8guFZpXp/GD/Ogjz'
    b'rcpqGJSpWry9KQ3mmV7x75PKx29VixIezVWbDQzGVXHcEzLCkXCs8XnCWXA6HFyB2pcTHdfhLl5cKDzV/RylDIMqxtbzPXbh'
    b'Ewp7INVtiayzOEOu1aQL2UOsh0PLSBYwbQ0BR0bXST122hTJkCtilc0jcTGHBxvvKI/lFLF1MINeRnFCzlNpjrCHFxS1MkOs'
    b'bMA+eiOtUsPG1e4/Ncc5yWu3hzlddxxfdxqXxiclumSL6VQ5oYYhAhJ7A/iZ0xDRqmtocgogHtmqqXoRKpqTpZrC9BcDppRm'
    b'3sLp1Yg/XESPcKsudeuqobC5KA2z5xcPbLZRq7r94HtfRCXnAAWr041W+BEwWrSoNJo/YbWmk2ID4aq3OquiTyy7muT6SCZu'
    b'CzwslFxYTH4cRZ2xju13Z3DhbPUqwlFxJO/G+TvmlhjUiGpQ4jPOwMjqYOSjqq1seASct7VtrmZb2TNIC/QCIszHNyZTe7vc'
    b'OXmAQZAbAan2EuRyEuS6UuWtoOkyZui7482Iax3rBUkicKomxoQVb+cQSahGno/3++i0BjoFt+RvQU6lNp7JcKVs+1cicKtc'
    b'8t7MRrmyRhMkb00/uBpP3yGzAbgEL2fbucWl4qQWRl8OMqx1ogyteaHjjdTgSuh+Hdoh71gJQT2qVEFWJabrWfE9+NF6iyU4'
    b'atdFnVcXgEogxHdQwS0NsnBukgaCLhqUBGlgusmr7uNRl1cdscdSwfhWO5Efrscgj3WVwmKwyIwYRy7XITtwG+cWtxFIjpX8'
    b'kQj0AQVpzNAAEeQbeUajbnOcTrbwnzLquDxk4si62e5pTFS82k4dDOvb9RnGV7NYLzouNOmIEhR7k4bIZ0VxCqzU95Ord7JR'
    b'vdIx7wbtsZw4oyI8Dzlxol44HxzrZk11K22PGl4sjaoolIyXNaV6Hrieb48wKHjsmEe3DG0BXy3q94JINSlVVDs6HisWnLkV'
    b'SkDuugVU1C40uANXU19N/ZTZpFHOkkeAwpLVJFTJbtCEsBtjUFdb9cQUvFoE8yyZNo2wVQi2il4Wr6ZUNqiTJY9ZzUB/1mTc'
    b'Fp0EK7+0HkTSSr8Kn3MerkX0uCuhD3D6fc/t0fjPkA/P2sMjRDLEFR9XzWxWpGxNVLRBogID2TvWIO4Bi+vM54KqIMvLZcg+'
    b'Pjkyd+e9V8o1H2vZbUx9L9UCmd/PMr8/vKFesRt7S3a/X6nON/QoBdlYiPdLkgTcSEsyXebvoIVzxH5BTb3l4IzO+vYIUbIm'
    b'xefqlnFxjnqLtZl4GOfvz20yM24oVgu80qppeaiuecDBBd5zNa5iVOdVjOr8Nd/V3VktTPlVMvhGLdPrUYeXMw3tqUko519N'
    b'eoIpabNNoF+h9wEen6HiZGbDdyaFXNz+piYIEY83rL4MvUHDVXLGbDW0x+9VbEU5GizaHUSyk4gF3deqbaO86rGl26bdvCvB'
    b'Ng0kwO8em18+NlXjxvZV4LiORa2viYWI491hajBMODHnx6mJgIzT1IJpQQSFBkp5xHTdWpIThsjE+fRx7ExqilTRSn4XVkn4'
    b'f4VcQmZdv0/w4JbQQcHploGTcMUv0YOOMxlY7TlnXQRrMn0Uc6vrIPeZ0itIk8AjFiMIqYZQMu3dteKGjcqUOd+YERgGlHAW'
    b'OOjxEXQtIdkJVY89ytc6Ld9sc8aGZuw49krhC++HZFiISmoDWa2GjyiliWZnQhruSfloAk4Y/VZj6u4Ds/UGMMSTpIhSQ8ML'
    b'u6ubpNfRECM2GoH1iZGzPcVWmWloI4rjfUjxu2WXKm/Zkl/SBmNMPZUIa96TXsNa1RYNu0NDXe3iV6o9K1VHRbB/cmuMQIvn'
    b'ug7aADsTQS3SAmHoE79qq14lYIgtyqThi7mrH2b6Tb8z4e9ge+mTdsePp5vVkOM/bNaZrmGssafCiwqDV03wo+x1MOGLc3HN'
    b'2kNBZjEyLCPVItTScmLEughmqWceVT2htHNMAsBgJNiglq/80ExjobWpowNyLyOLN/IhbBbByWA6gZj9eVnmJHAWdulhvx7X'
    b'jwJdVcetjy3uYZ0aGUPGYeS6SsbRGVJy7Z3o2CRh76gPw9RbXjBlM0fRFzYkMBuD7IImWxlmhawIH4txv1brEszhZKtzQrGy'
    b'UZdpf1QY53gD5Bw/gnJGEynw95g/KuevXzPzknrRzgzYyYKBQHm8cNK6LRX7YGCJLK0Ld6TrSMygZqLXbc5FPl/WbUKHbupo'
    b'FqPc0B7YZxzXZKc9jOwQsCUsyr7ZWeXPyuRJoZWI0dOBn2IcVzHYEMC50QZfViPoJJ9Q2wv0HXshYpLXpIjdC/t/VrzvKurn'
    b'NKhc0NOfxIYwwqzqIPCMeRYu1J6fsOL8BO9WdX7C+suv25+u5id4v35+/7p8/RTX909r+OTSEty8vM9z+vQ1fv6SpvDFp+XT'
    b'/Pnz10CTe59c/BzDNH+eF7emL93zE4a3xRqhUH7BnyMU/hyh8OcIhT9HKDRGKAzPiSvbf56bOb8j25yyzSnbnLLNKducss0p'
    b'25yyzSnbnMJz/+d3ZJtTtjllm1O2OWWbU7Y5ZZtTtjllm1N8uoz8jmxzyjanbHPKNqdsc8o2p2xzyjanbHNKTy+T35FtTtnm'
    b'lG1O2eaUbU7Z5pRtTtnmlG1O89Mx5Xdkm1O2OWWbU7Y5ZZtTtjllm1O2OWWb0/L0Zfkd2eaUbU7Z5pRtTtnmlG1O2eaUbU7Z'
    b'5rQ+3d/T/2UHmG3us819trnPNvfZ5j7b3Geb+2xzn23u3dNl5ndkm/tsc59t7rPNfba5zzb3bmmOvuBKn2XyUfADf5gODqGO'
    b'pkMghvMajgD8LF0s1jSmMzTyohVX+3uJWNlwwQNDmA+iXzSDKjvYZrG4PuqQIHqUBWXPx4yOcmClRUTwSNwQ6udSG37h1fN0'
    b'YEca2dEBS7rBTAeNSqPAmwRfnvUYQVPRIWqw6GUUMRniiLFPLqTsgXTAJmT431HCjHbn3goKLDJiTqpg1AWnQtwQSV/3g/z9'
    b'EvHTiy+25JmG5LrBvCYQO9qx3B0y2iuTO2qyl2PsEtssqYvy4R7Ia4DGjpoEMfWFPd7v0LwXwFe7uxCkB3zA7XD8pKROt2FQ'
    b'LKPbnk8ceUNYbG0jbabKo/H8wTtwtRDnjZT6opa6qNh11LkCBrVNfG9Ehb1q9HezuVbrNhlxw6pa42HSmgHL9Uniyf4jDh3L'
    b'o096NWVdV3luYC1gAUnefWPQeWqYkgEJaKBJ0kAD0040HB8CFuwJ7AmIxuKup9q7ihPZ4qzYMuVyHqoicugXHKYs3FeAU0UH'
    b'esTkhzjUVJaj0754rLE96LYXFFGKZ1CjKNrzOPZ3FL7MscrvqFNX8dMe6h8EZuglOQvZQK4C8EY4keWGHVURuxm832TwaERP'
    b'UdArviM6Cn0/LrLqtBTdI7HNQ0vrzqK6zvKoTMP3dVguMCSYqgnf6uqQUfQMGmrCf81qQ5WDs3KCjzxIWPNinp4sHGGeVT6c'
    b'98jAFCM+w9oZItFZ1ue89QEVAWpUWJdxuJYdC9VWVO81u2AtwvUw2U7j0bmKkaqQ64QEyDJUXfDbP/sVpz0kTYe5rUMQmkII'
    b'brVL+PH3l3bFvzl9ixNELHl/VoW5e9UoAWyMBQVpHQwW8FVZhGGxFWt/FCe0N0NYEiw3xu2azabiqjMBqyk4MNybsnc+gfR3'
    b'GiAXULwozH/UGweOMU/OZjqNGueoOTrGrpDpOVAdLuDkgg8oFHmx3bSYLg1yFXpwdAcpwEv1EmLBw6BnoyVD4QNa+BPHlMk0'
    b'X0MgwPVhGYg/ERBT7ixY7TIlwRhZvqtqA/LTictkzvLwZEzai7znCCSN9Kf6M0npTr2a1d09HxuSpuZKltHCpIge+Lp9blEv'
    b'By7Dpgm2fBYkU+JwOY+TGsrocnYw/3LCsZg44pDfo/2C/GJPJ5QhEJxW9V8R9goDHoY6+hVgLFDJBQkO1NXO9hfo3FlYOVlg'
    b'g8dJ7oerDOMYT+RB76rgGyeuMlohWZSeAaGJJJIgy7l3toPagME0XJE+VYZZce5GY56U7yd9bOqkU+pUGQO1Z6KRhAZbkSkA'
    b'wliOj2PlHujYYq9Mj7Od/cAUBAr+OpvD8ErTFY4nlLFdHPp2YZ2nYmz8aLx11N87yh18hrX22Jekt9Av2BjW6qBXSampIWAl'
    b'+/t9bxWB1lpR8rK2QKtkgi2y4nBovPcEGYRBRr26sG6x2vG1B2ahZF8D4TCqMzqNCFM5mgzhgiR3AUNWiSkX64EOD/stXE7i'
    b'9i1czuHwE4fyXMcNm49/k7VuvBzRdj6cuA8KjndXzVQgdeNgcoPUuHOgk2fPrvMVEoqiIiU6VPDS5t6wVv+5wM9MLFWVBD19'
    b'OrOAY0HqiZ5R8KBZAwc7QqCIrSDVY770GRZmfNKssR5REiRZzQR153GN0imQIhfY37tLjUSqmpDSLYqmRNTn0Zxk5eDq0FVb'
    b'qp2lkwCpAecet8coEIz2FOJtpKa78p5jtOz1kY1jzbLlrXqSLuwruQc+UqQeHs62lIzJJCNPnpFAiQe9xoP8ztoyR1EXKVHz'
    b'uIfepUh8nOo7LvUMXbS9NkNse8SV8yBByLGdm+BAOf4YD3wrglokkLPAJxwRVLrqyCbofEbppXg5VE5t+NBq4U6SWQ2lGCG+'
    b'tSJZVD4bKpUkU+xyhtN5xtN5BybTogq1WNxLgUsIqNMgNcwAh8wIhxxp3XIzkusM3c6Ntzu0EGRVSVswp9xhEASYY3NoC31R'
    b'rwk+YM+92CYb9VhGE+i/wfbVbweQFgD0Bi/lh85RKjwS8VIR5oiLok2jqeS1fYB1u9i89Dup0YdyImJCD0ULeV+rBhLhLT2D'
    b'7k49Xa/JtN8oaSf7zww2znluySIX/PPKjz1lx3IoLYPJt4qgkF86o9xQfb8+pVVWzeEhp6bfJWv8RJoGC3ZkZaD4V4VprzYp'
    b'XXC/NOET0hobeeVMk5dGX1Jqj+bp1+iZGBWo2dmcjwiNWBGOzvNgd0aJgUtN1bQBFElM1aeK5sY4GDmAHi4oVSIxEs8oGYWe'
    b'0pFsWYfuS1AGj6gsMhrNmFIyN/DJCKZIxaEn0kRLMLP11ePRJAid1zEPl5MIDmeyYILSAKyxELVUj8Xt0Fa9nPo86gVbqRBj'
    b'AlNd54GY/mMHWaLRTIg38LzAKJ9NItxliD4IzmPZfLaJXD1Q3j0IT8Z2pQLAMxv8fTP0m2qC/JM2BNVofIwqk9YkGSV7gwDV'
    b'ah4MFBWmfcr3jGrpf5RVVfNUdV7FXqqnz3DCDxAQWJvfSczcwZnAxYv+IDl+FUWLc1dqJ1SVkCBoiIJHfM4mOOJPJsG0M0KQ'
    b'byJ21cE22ksUJTL3FVOeU3OFg36mPaaUuzw5KQHwJkaS67yLFahdyMXXGx+PaD9qP0u94LL8IbfF9ZWAuqQqTUsFrWSL1Us1'
    b'aYf0cF77beEDpoC7MeCkbn2/RDQ6pCe9VlbweCl3iz9u0Odqy8puGhoNwl5ve9frIV11kLlRBzG0GYI6Y1yaZLbGlvM7EWwE'
    b'tsqzvDGuzpoofbcKjAP2rg01CSlJfWQXEKcZVyaw48Hg5jsEtpD48jPptL6PVovCJWTyhgr/AfkQOGncgusCsGPL45mfE3Nj'
    b'JlQ9IaeMUxZ3I/x03qf/MP9TlYHwRoUZrHyHLc00U9wA0LuGvKuMX2STFLqJQC0PFqm7h4L1wV4F5zru9rG8RdFAPdgguPQr'
    b'1CL3tVnON/sWTNCqwxIKKRIkBv6yi1zbN4cdvxGOX2E5Sx8UFDzUAQ5eF9tqL/FFdy1nFGlOROmbIN0o/VnYYgvOKZnhbNNu'
    b'PApyeOxvOWPP1XbtCaZtncfDGXGv5vEQtWkuaahPsMfli+Vrj/ui0WJOpy3k6EGGA2mK+jAJX9WPTU62VkVWsWkHSMWRizk2'
    b'EkWONiFjxoJQlMZ2K4JGS5W3OWq153PD9MfzVfClt1QuqshspWxsjBdphsoa4pzkGT7LhxNbHRV2xXvczJbEoFeCFhx80JRx'
    b'vp6lok0LbU14QSZQrB5LpHC165ceGDOeNU/JyGAVkFfJfy1mQdLwIgbcrVzHR3MqC3Ih8GkhWC4bZpwpHwQpYjI6hfup0h0I'
    b'j9bdoZ7REfi0CzwWv3XRfvIRUh2hkzdZPCCZVfFMuVusArbVRhhiPTNSNB8IuM4IsSegk06DOOaOyM8e91MojCuSBKJgzamu'
    b't9CRRFDHH64MvlWuoJpIpbMCyd33IGSRISR3M85m0xkgufyxOAyDRUBD+bbeaZha4Vy0NXSJ4VtTFZwHVAxV7I8pKImR0z9Q'
    b'675X5C5R/+45D4zxQA6XRh/PIlPN4giO2vZBIPVX/QpKZVTpX4Cx9eeLzsNgvRY0DDBkp9VO0hzHFodO6jqraDpV614MGQSg'
    b'p4nseHAmVWQXpELCYvYalbIj1rUOUx4NKWQPhAywHIJEHg4+RbCpRgt0PC1yaxyOtTGUkgbUBKzbnwaVgcWrcXo3Rd0/edVM'
    b'oeOwMISVbKtMmEBN8hYfRVYtRDxNyrp+R6UQMoMwQBoUAmvQR0ZETUK2TIzgrPguSqHaxSlJZzOQ0mRTo6qTgJlJnbvcT1Wc'
    b'JDfpJRQ1VZFu2fDWgStBMO8g+ZxqnRS4R/DwuOBghe3c7zyUZ0Wop/S0f2DKs0mbWQ2lZuPcHmUgv14P1GPXdN055WRsVMuD'
    b'W1FR6VVRAzkCpJoGObqt1tlsUps9GaLcV4xXmHE4mmPyrnvDY/cIv9YEv6UaBGEhMjVCIrKy819DxxzVtCWPBoY06VLamqyJ'
    b'vwCt9w2WLP4nr4e6O/VQKAwWBqZdDyXgGB97Di5AkJfwwJH85uKb9wq1Jn7goszzHcFjWdw2Z3ucv9wYdV0pv66mcjKGpM1Q'
    b'1LN6jT6dyeS8OqBEu0FSYBdTaokzXx5K3Wa/hga3WWUe9YU8l15wtHbExVACPxhTpIUOMf9coyuOi1o81OfHlr5cV6W/ITQ3'
    b'AeMdGfCypEz2nphhvjpoUhx7YjFDJqn2Qg6LMkvJ7g1014qcaqx3VPq6mgTn7pb2pRporNdaukotPax3vdTjrfmr7Wp4q4oc'
    b'ZPmwM1C27paKePRMlo+ogdgX34z1AVVUoiwJKQ5bG6hmq1Ql5NAa/GmA5tWO/iRXzCI7DqrnPV3rkEkCd0WFLM9LxGWxk7if'
    b'RkbuJSGzE0KoZKzqVKvQ4UJx9gLszqqYFWumYKUdLwfCtJLThdUcirzGbOMjCNIB1c3JQYUmXFut+WaVVkUibzYPgGib86ow'
    b'vib2v5rjN2ugz+MTAQq78/Ah1uodturKCsKCir4wQAI3VuTUirLDDvmNyZbfIGUyQlDrNIvWMdxM3sRt4LEdYeFL8OmNNmw9'
    b'iVC4ldY4tbm797pgsSVclmi9eWQlY2vc6G7rrHEBshkGLgKihUAPRVJLV9TqItB9RFFLlU+6JW5RNQN8QOvCZKW44UqkYsHU'
    b'C5t2F5yKrNlU0sR6KAE/K3rs7J1kUeSogBluHpRBOFXX/VjTzrGkdjRSUA8iyYDWH7Sqvms5hdITNooGdN5TrkMVpW7r4LHU'
    b'tFqt9GgetDmgXZUg/xEdUKb+o01GSg1Fszgocu+qzqSKsdwtgP3gypcuS6wrQulL/rynfjBj7gTtrGkQRC0+G9nAvbUR3MjX'
    b'HjHYa3G0jFH3Yq4xqlzPqi5xgLF1oiTjeN1WD35XheBoi0IsDaZqHPRZhmKFMYjDUMKZQUetdCNfz8orpR45KKEw8aluKTBA'
    b'OALqOcFc7MUsF852KaEFpSkVuCs1r1FFjb2tjzxBrjLJrRhb8xS82rAdp8vZtBFiX98xMdMMkSpUpQnxq/PdYr9Ynlnx8To/'
    b'0exRQXGcaFZ22YgUwic8NNDaAB9MaiE5qeVEctLlBNgIHTOxntNu9Ao4EGpwldbiao8MkAgvAsBeIA10L4/syh/XagoEVcmV'
    b'WSaA6rFDMDQM+jgFs36C02nH9qDwpuTp+AG1D/JihE5DsRWGZNbiTGzLiYSSdwkZ4z4WKIssqBRzIKKzjb07HKHjoKtmtnmC'
    b'Hli6HodSHOhCS/4DWX1I+/NeorpLWxsPZ2JbY2psnLaKv/UxPaVOEy+ArFK1bj7dBDtKjRGmMK7yADsPDZspU8jFokTeK7cd'
    b'rN0lPbGtMCpVhsVMAlfj+TqdzvHi+kN9/sZP0n6KRQUFTij2bZGrRvkqY4aCHX8WIruJeFntP9XzPkgXbY9jlk6/eSKUk+BE'
    b'pf1woVB3c2jPD58nMcuzzJ+sq9FKBEmKM3rz4VE71Cl22NXjoePw/AVatoayyThzLhai2SiSESeQ+tUQ9XjU6f1oCHc3ADsP'
    b'I6tNy2C7jU2al1XEVI0lF1jgqjUAN4LghkeHPgQY/HCgUNDbK5ioh/iA0g2p9rgKAf79kJwv6HJpuJQY0OIBrXB3nO0a51jm'
    b'ajdYD51EtKpi+WAMuHZ3GmM8yIdcirfXAzXoGzeFqGQhVfyrBQfx1u1SoXyD5NXoMS83LJjR+pnYJ8i2kuxSIVPTT3YWw8Nj'
    b'Xa8/aUrXd07nGqU0e82GEWMfG5oEnR3RZ1w7GyfAo/aL2jx08EsM0BkVaVSYrmCWLGZTJOE7IGH6QdAwuwwHijEGvfw8AnwT'
    b'5Jsbui0w0oM/FtUTuQ7Vz+okUXb10lwr1POW+UUUXn7HM7jn7OWoUpBMIsC8otLkpAyiGhUWhNNDJp1QlESlxSbeQ65fSTDr'
    b'Ne8j8W6lfwJ4q/Q5ANmQVVI4p+LQLJPJ1DvxSUEa9e5RTxTsY1ON+izB8WKYIMSQoUFUZoxlUUMibPnUON2ttA3aZ1Fb4e5M'
    b'M5gWDBrIRYbNgQzbYjecV0SIiipx3uKVt1Zc6wG0BQDKX5l6SLUJjRLFAhWJBac8CCqvoiLApwDCVMBD/ms1NUFKUWWWtego'
    b'V48XtBAcMu1sBbSqu9MLfyR7hpqLiLUbVnrkxgiwCVLIqUohV7N9HjtLw1DFucxxJqsRc8EQVtFLgvZYQ9CmkpRTVeNL1Gnr'
    b'u0L7hyeQPo1hsKoK3uG8pICVlgDJnpbir0IRocTYXNXAmBbtpNRH8Q/UYswmm70nM6qoPVyZNJt2ACYJJIR2d5gtnFXJMqq6'
    b'UqwcWSYXGg0+zNSjPEo1lClgR89NWTEmQ9gmWFaI30FO0Y0TalyuPFxZc7t6Hsjz9SH+AIoRmlKEmixyz/cwn9UkCPSWBskk'
    b'g4d82onipR49OrFqzxpI/PQxxIDDJI6LpTH7Jra0FmM1J1mf16zMOVWDi6Rc/aP1h+iuJzNxNsb5bwNW1vHkAiSf2w83y2iV'
    b'nGQi9xB/AJBUA0fVE6os/1A9ltnibPAJHtW0RmvIzLXSVB/6isVttVerGroOQ9lB1KozFBRJ2KP3RYdPP/fRYpcXv2dPf+9m'
    b'LmwHVNJwUsu7ahjUK5zVsC4GWTTrlFcNsw0VMplh84XZlkHrb+lWWthGVSOJgOkepKJ5g5RqT0kcgRSnT0lsSiQ21OYfYmCj'
    b's7sdFijxsCcS1EZMLJiGDlW6nzfjVeH7CFh8UeHQI5RvfbfKSMb7rTKoanX8NKmFEV1kGaNx3mvKMsSWinlqsqJYIb/BirpQ'
    b'Dh/bneHBkI5neRfsjjhI8VCJbSwGGbUqYFyrhyZbk0j2AGNLsBJL/74c00qJ3KSa1mRE1AsLFXjEP/TsraGLcQ9rP4KkJf/G'
    b'cT9LviYbKRfkoegN4cPHZV53M0JpbQEVgFRDwFmyYCOwZKO8i4tdnIdR6h4m33LI+vF4fkD+73/nz/o/z4d/+cdf/sfbdlde'
    b'D/796z/+7be/bc+EbUG+nvrPX//+b3//x6d/3578yz//6aZfft3+9st//fav/3z/29f/+Pqvv/3v3/6yv/Sff/tEMeUXfntf'
    b'0tf4JbhIKy3uS0iffXz/Qp/fv33xX9+/fv4aYvrqpy/hy+Q+h8/flhDjt2+fv5Cb1vdpPj7x7//48vf3r//cPnJby29ueKPh'
    b'zQ9vYXiLw1sa3ubhbRne1sdxAf/5v359//qL8it++/rrf/zS+WlDvh9v2+H1tt3lt+3Ovm13823bN2/bnnnblszbtlzetrXy'
    b'tq2TN8qfs71uWx5v26p82zbS23aEv23L5G37+rdthb5tDuRtM82bz1+4vW5zUG/bwf22rZ23zURvm0t/29bP27Z23jZbbde9'
    b'/S9f2fa67WR5206Vt7C9bos037Yo8207Xd62nfm27cq3LTl4i/knbK/b1trblpi/bVn527Yj37bj5m3bkm9bPv62Laa3bT++'
    b'pfxbt9dtu/BtW1lvaXvdtgXftqTibTuW3rYz6W2Lbd62aPBtzjdle92WQb3N2+u2c+pt2V63bK9bttct2+uW7XXL9rol373t'
    b'dcv2unV73bq9bt1et26vW7fXrdvr1u116/a6Nd/m533ON3rKd3rKt3rK93rKN3vKd3vKt3vK93vKN3zK73iZJr/jaZyndZ7m'
    b'edrnaaCnhZ4myjZy2UiOntbM78h2ctlQLlvKZVO5bCuXjeWytVw2l8v2cv65API7sslctpnLRnPZai6bzWW7uWw4ly3nsulc'
    b'eK6Z/I5sPZfN57L9XDagyxZ02YQu29BlI7psRRefyyy/IxvSZUu6bEqXbemyMV22psvmdNmeLhvUpefKzO/INnXZqC5b1WWz'
    b'umxXlw3rsmVdNq3LtnXzczHnd2Tzumxflw3ssoVdNrHLNnbZyC5b2WUzu+W5/vM7sqVdNrXLtnbZ2C5b22Vzu2xvlw3ussXd'
    b'+twyzz2TN022OWWbU7Y5ZZtTtjllm1O2OWWbU7Y5uec2y+/INqdsc8o2p2xzyjanbHPKNqfnvnxuzNfOzO947s3n5nzuzuf2'
    b'fO7P5wbNNqdsc8o2J//czPkd2eaUbU7Z5pRtTtnmlG1O2eaUbU7Z5hSe+z+/I9ucss0p25yyzSnbnLLNKducss0p25zi02Xk'
    b'd2SbU7Y5ZZtTtjllm1O2OWWbU7Y5ZZtTenqZ/I5sc8o2p2xzyjanbHPKNqdsc8o2p2xzmp+OKb8j25yyzSnbnLLNKducss0p'
    b'25yyzSnbnJanL8vvyDanbHPKNqdsc8o2p2xzyjanbHPKNqf16f6e/i87wGxzn23us819trnPNvfZ5j7b3Geb+2xz754uM78j'
    b'29xnm/tsc59t7rPNfba5zzb32eY+29zT08vmd2Sb+2xzn23us819trnPNvdPr/x0y0+//HLM+R1P1/z0zU/n/PTOT/ecbe6z'
    b'zX22uc829+Hpy/M7ss19trnPNvfZ5j7b3Geb+2xzn23us819fLr//I5sc59t7rPNfba5zzb32eY+29xnm/tsc5+eJ0Z+R7a5'
    b'zzb32eY+29xnm/tsc59t7rPNfba5n5+HTH5HtrnPNvfZ5j7b3Geb+2xzn23us819trlfnudSfke2uc8299nmPtvcZ5v7bHOf'
    b'be6zzX22uV+fR9nzLMuHWbZ5yDYP2eYh2zxkm4ds85BtHrLNQ7Z5cM/jL78j2zxkm4ds85BtHrLNQ7Z5yDYP2eYh2zzQ88TM'
    b'78g2D9nmIds8ZJsHmh8sBnge/rpWBSlSoiquwBABBq3PrjEsa4DOhnpkShMdaWc7q+TtLTJwZwp+YmSCN8AIP6jcG4Aflh0I'
    b'en33epADdkGB/cVrq59zBUWFFZQbGdnJaB1IbHybPkjkHI9syt+dWZmXtzopkyEe/F1db+IZgDEw10OSomoTrTpJgtqiTOc6'
    b'VSWZNYWN0pt7gSNozVVKqVnK+lU3bTREnSX1pUCsPKVNlwwTCfHUk1XlVURFvqAakeiRIWuQ40CIM6be5Xex0M4lRUleLp8N'
    b'hvttVkYL35YK0tjUhaJRVS34DCXerVo62JytNjJjbwcoYZ2eNthSGIQzoSQUWXomqXatOi/KyV4VkjeQ97Rw2bHWSFaBPZ7o'
    b'Qhw01BmGsAJAfk3THFUrhLk1bdDJ+uUKcg5QyDPnsEQnPiA6+ICD/GGPd212Hx/Ol0zNaa+yPxwq5wQufi6wNXQzXMyeTUss'
    b'LRv7L1vmcki2Lu106AvH9h/KyzhUyJQnxivN6KJbOLHlJQayNzwIjjl3MFVzX8nr0QIYzeqbnMYVZD/qYQFC8dmTmxQBjPQN'
    b'VcqoQLBJF/dcVYXRWR+64iVRMw3GdNx9KcSGMmrjFDUr/Gvtx1os7kYQJ6e6j1xNTr7b2zO2D574DESemXFir6BMn+qZCJIN'
    b'FGsw2dBQhFY61kIX5NAuMyAswkbaw4Pn0tls0tUetkp+cARbLZJrx0cTaueqPfKXVrlrPUwL3vOII2EwhVTwCMRGaEfVYHtr'
    b'uBYw8M69ZkvGF8clkjHeSC9qEOgdIl9TJc5KJay0BLyTmKTtpJMgzpN7KG8SXKxZBJVl6u4syiNSLP07Lip9x8VV791FQ+Y0'
    b'fHeSoGhk/OBUgW/ZZJMzJEnjtQ2W5Ti7x8YQBZDrh6kKZw6ezCHX9a4vB9xDexn3DfFkBi5cJfHIzYO1lkMSix8eHvFYsgep'
    b'e5juUj8/qhIk2GisldmKuKM86+PNe4h9MkWBt+fWSvGls8mQSrzMuyn2uH62RbbuXePEf/tHr3WCaz7bLWezT/cMaflZ8HSX'
    b'a1lSekC71hokDHWq/sqKyUX17sSyTgBJC2kPKuuKmkIrUj/XQ1Ik2BPHVnkasg9Za5K7JipZn6CFv72KHvneuyYu5fImllfL'
    b'W3p8+cruwTM2N7VxizIIQcB/LNuVBivA99+tj7Ri+NBsZrHn1hVVSn18zgzM4cDFqSRsaOp0oO4FgsdTQ4rKKWZ8qH9QB9QJ'
    b'jtKyt3kf4wGO104yIVtt7RRFeVTuKrIVbNxwxcC7xJOMFd0GtrlgwLk7TpzCrY2mXsHzDLIzYDn69qI52lGSweHhEWlo6a+U'
    b'alpbeBql1sBY5pYESd8aVuyURIH7lKVDtAGnuR5403EcxDvZ0GinQ/xeqK6QLQVFfEA4SmsijBjtzk6+k+K1DILduQyXKsoT'
    b'ZM1s7R77E8okJiDkV+Hr4eEBSq/Dz4AUnNHw3Klpy6WSJyGJFQZQlbnK9Q7XE4VOkaBgx2oiuzm1bq7kSsSYsgNK1fSlAiCW'
    b'lPCJFRST7QG8HqjqrFqVJI8vNSY8CFyQMdzGahSGANLYca6DAiTlNMs8KgGjScQaGIM+SjAaYlk3AI9Q0Ahn6APU1UNMJf4I'
    b'CVmqHsuYWLnFZ/RTtYmxE4qqycXK8DSlyQvVYwp+WFVrITLWYi3C6dRE+ERUVPUvFC3HK5mUylev0AJ9A4bQoNKpHR8/eElC'
    b'KmOJ+rN+cssqBjw8Tu7Vjhp5bVkkzTQLPebGCOJQo93s4WS2vlVcz6RyP4+xiwLHuWYlAFw3S22I6q/Sh5EtGSs1LsoAP5Lx'
    b'CZkoA1vN1XoPFSvZcplBymcFmCMofpgJsT34HGmlp03OnZJ+rG9A3p0E6XIstDpOgseapXdCTwRRdIk9kc5M8PVvstaVB/CC'
    b'P5aonpllxUEbZVfmK3xkiruYcnlZ5JciidhGP4KwR2OgHgbzcixLiKhlJcj28wRy6ZXEh9kAcoQwE6R57IkFPnQxOAS8zOAW'
    b'fEIlF2g6NmeWtZhYkofCsV/l4x3aOAKCtaGBzooV1eLRI/AkYwgPWOnEJh1bpH7ZgjnLbpepQV4AFK7c9qubfN5Ux8Hrg461'
    b'mIoIC1zrIkdhTSzP6ynontsvwlRRtcDLXi3rvcdQlmBDbh7ytyKbscjGK21woQdwM0A9X7ZURzVJX4A3tAjdnqskXAuB5agi'
    b'RHZI8u6CBHzUXQSZbZX6Hu7mSONnO4dKqAGZsEHwrMkkU7SVUPiVQPhVcBbv92sXA5YNMyoDrcQm0rua46CMSKt6EvnKx4GI'
    b'Eq+EJs3FkFhcbDLBUEllslYs0YlV1tEopRlEmFpUw6BDS3Sap1UZ0FHcDMnFeGycNHD2Cy+k1dDkjijvzINwMkhKdLH9M9u4'
    b'ycFAWKCqvSCOfzAQTBS+nPixeiyzjHg5tTpC0Bvr0e/tmXm+Car2xnkdBJELfoi7ShuMfAGGWZ6V3AbPzjUGL3XHuECt7ioh'
    b'IJcb56h1Cykzxkx96MDZHjCkktzABGCo5IcBGTABKgqe4Ls8QOc5FKEAkczIw6vxtdDRi1C+M0u/59k2aw+PS5/tUaPaqE9X'
    b'dRyLkm1oDoNYka0Dye4oy6wLj1r0MAWjE+NpIXkY5T6A3uk4qIfQMnzg0FnU8JMOHkJVJtjPg4v5Fql6jIM5GuNJYPyJB0mP'
    b'Bqzd2r+tSm1fhbZgeucqWc+FXk4/o3UE6psMoyzeWilBGGiWA+Twuxgbx/pqMTeY34kG9soP7SMlX6BspgqjLjjBVaCwUjMz'
    b'VdOhPrB67YYXL4vtuxdUOUSzZE46LEYfh9pxVcmQXuPlCEyc90PmDKtmWwIEeXXVE+d0HDkVrcmcj9It12DEfJ4qpqf2mLUQ'
    b'PHFMBjjPoF7xfmUoUF0Vu8K2u0jA/F/IWZw4slb1+A+DNiUJFEaFDCYrlaZKpEheJFaE50GQUsVOm+VOm+VO41NWikDcKjUf'
    b'1gEQreYQbK73N7MSW/cOjMdGHCGRGD/ExUEuwh1qDlR8ztPgzLFWJenRMSo5w5bLVwlcMzabWR58JBNMGrG5u5Isf9YNq6fl'
    b'Fc36WAY54Y4x71VU9AJM4YfNdyCmLoJjRke9iGjaxNaQvHfy8ATPgZ09o0kVEp73If4gysCOqhmEY3sIrwKA6LwdW9WNIPdR'
    b'miAbPXJFI7A1hOqHpYRXnZR+0OT4JUWrOfVeENKjbCFw4MCTWSmcoN45wf506qjGE3yQK00A7qbKsmwPImwPKkGR+btJbpjy'
    b'eBF1SVs+mU2awWzcS9DIG3HMQ1kznQ2O+mLpWis6FcbZxPHisJ2XDt0F6eOC0S4jlM0DrxgyXXIZO4jdOckxMjQo1ISzJ+LE'
    b'DSweveD/lCDG3dHMbUgGVkLffZ3uq+r9PArckZTudn6opmjjIQx8+UpXS1kfiLShfJyr+BpVc3aJrKr4sqEyWo7io3RCsq1K'
    b'TIzWuROzPMnOo3CR62Sx6wcL+IaFFRLFSmx4BygWeBAQOAJBe+AaE2vFj1yl0VfTy7GFU62koIwr0a6ET9HTm7Hvw7xOQjxB'
    b'HS4B6uPnzw+mnix0U2Jz5TRYK6enP+lWP9KKVasj7Wut3yO5DfIELo/napao0eoDJdngcQFHN7Sntwag8MGzysjuYI2e6aRR'
    b'ljZduezZE2WI1+XEwwDz14PsoOecPSOiTtIKhVLlZnnSzMPleF+DPNNgzXRUqjVJRagETUO33nUaFLYODDhp9R3+AEqvl2jn'
    b'lXNQfYM9A6xuE8E+EhgMYZbexLdxRx1k0TCYy/PEmByUAtwilqcVAz/YQF4evMxXeUNzMuuot2mNzU7e/WwlUz/C0KzpE6k5'
    b'G199EpmZGCN1w5n3efHyKj/zZk3B7TWQhoh9XlHOjpcIVnPkNAHcAZklDeaUK34wJ5EWBE3HFQuspM56J0aZaMCHJ9FTlZqd'
    b'AWScBpWRONs04hmorX6W1NbzOmcjOHuwXqCxGdHcUZepQDTgTY8GcXqP/p3d8zQBi3VCdmORdrXiQJdgPIRcHJybK4BOVaOD'
    b'IFI/znZCnDwSo8vrYisToE4TsC5PZGy52OfGxi5PnyDePNRQm04sPRP6wxIecQbOB9FppRPw8yYc7TjZ8IqvtxQ/SovHNIZl'
    b'jjqZlO/pvu4Hr3ZBiEWiO8Uu1bJbamWnIkISI5wLK8BesE7uowDtKLdqiElt/mYjZ1QkfMZxkkqn0VnAN8dIqv11dtuCdM4w'
    b'a2setIG78pBg06CaaAwHO65aY0azNyb0DL86Llhci8a95ANy6gEg0HlUT3loDjBVZ4xV7TMQkYdeXYCLbvrIGl9FIZlRXkbz'
    b'DF2wjXaRbbTn9dtzuMqS8ir9+ahdaM2DDoAarhbzvEuLGA6qQTWN+ead2YYp2nGnIMCxNb3JS3KK2Rw46WaEK9E/ieSMX4Le'
    b'kOMTTP7QKnbAUs0V0YaKm2M7eIpQxTiqkuda6PDWT5zbwyqvBLC0LgmP5WUdmeTV+lPcRk3+oIjKWt9k7lWYoyZxvtZfEUnh'
    b'ARHafRIBmjTL4yT8bjKICpyJpcyPq6ZZrDDXVNKDezQoa7WPERSh4nA5TekAJwzJARpuKw/QYAoPRPSYlQsN4HgbLcKLFB4r'
    b'j6UmynIVSRkxU5DlyYLbtAbdYcfHoEzddCBBtzTHD+vxiZ47yv03m60bQW47eHh8kHbYiJoEElrDUvFa+TAZGG5dnKT8pcK3'
    b'LAp1ixWnKvnCahb2Pnfke1mKXlTOZasATDC/oltreQSq9LakrZgsHa/9yTXmKzlgXUWan0tG0S/YMCXUhJL28HAW6YpXaRBq'
    b'IkesmeMUXQQ69EMVPx1mnU9skJ0K3FuAYM9ceL2eiYK5fY684JR2h975msOjR9Sl5YvfqJZEqI5ErHVwPFlndzNKoqs5ipKp'
    b'NZvExiKsBC5r3x2c5GVQI7FPLEKf2EmNNOVtlgv2yQ19m9uyXaLDUhCQlHj0Yciu3BJfQqXZZt4GdFsxfao5aD11woRNfNDi'
    b'HUFnlZ5lOHMLsdJewCciJ2vpwjcGMe5Dgho/AlJSYQPJr7QENR5V3e387mhG0B5GdpXHoboEvX/WyZ4a+fD4PSZDX0qhysc8'
    b'qDWUeZYWs8ipbYXL9eDDdEFCk0CY1jgukwCj3RcosaupG1pkEEAlgSR70lRDj5LiE4bL/kiLWWcUY8dmNZb1LpSTUXPesy7a'
    b'IJ6cheWs3PAh/o86uHBu1ghno5d/NgN0WMlBaoide9GMVL3kluPDie1PXZF5AV3DhWkLjjzOXu1gIgH5oDyh6tqdd+179e0u'
    b'hDr6JpPC+V3RWEZdKlfNxJz8Zi++4lwVvkFMbv+QRjgCB2cYevR+1VJkuavaoXGs/BW6i9gTqG4d7QZBmeyIJxKEkMkg6XFd'
    b'N6yPncO0k8kMgBMN9R0AH5ttlGKW6lrl8TygtjfeDFLh5IJzhCvJX5wiu1SPpc9tsPiAperjUMsf620Hd3orPtJUURLEo99k'
    b'rfs/WjNao5o5B11tVIK2WKHAzP2itX9k5TdzKu2sJi9/3Obh9UPNw2m40rSouOUEfPXDrx6RkTcUAx4NPGdUAZ2xOZhLQVS0'
    b'EVLaujhM6Bt18xWC6hWx0gNwDTbNYwWaFnsCa55rKwgSx5CDHO1ibLdOk5LH0dh1Hh0+mGy+pXrerqgDNLYJ6OONRBjuqhu4'
    b'jfSW50nCUyTX5gkveRsj4aeiHD+VJMKRbLTGSxRdoCa8xe/ESqFxeTEPLia06lQ5mvMjTUoLqAxWTZHjRVekWNlhMJoiNfYB'
    b'9m0Xwr1d1zijdMKp3MeiOnBnuw+69O+SfLz3VB6n2mxXgoM2i0z2IP7QvurfqaE62pmtqCBDTfqMIbwxIc+r0+ydXDSNwXma'
    b'LPVRxUxmrylcMjsLZJqT7IhgAvbONIgxHVyKx2CHE7CyoY3r+F2zMWqJr1ZYvftqOGAmY6BMJUF6TwzR9UAPbdHiycrAV8nl'
    b'WeRplgZVArZNYkEcQ1k/IgYuqrSrnXB5hwxOJxmcZ7plN9gz7giSSY6QUMRpxlqYgIFyLsjdQ5xDbRbDd4nBiaS15Y81F1eW'
    b'ps2iTFQD4kqjS6u2yqAee+lRHOUsVaISl1Zbw1A6DR8InZePqGutv9ek2o9OqOWYxio389qIvI1gRb83q63VJJMz/sQhZ8CE'
    b'BSw8WqJuLHKVVzWbEcVBjfRAMaufF5V2Aq+luUYNRzbCmhklYWckTZ9L1CwSn2mb1x4eK97b+qPQSV28zQFxHT9ktrKCasBu'
    b'6/QYL5HrxuRfaxzng0/95bojB5PAWep/vK5T+xKzQK+TgmEAmkt1z6/RaeNQBNbJLsoT2W4QFRcZMrB41J51gv4aPDT65EUi'
    b'E+v/Ta96FAEhzwp+qIvTLUQ/6N3ssHBn/XxrDxG3ZM20njBaxOhRo93PSbRQTEsTa9ee53juk6Oa4JHOcPKyHPKzziP2pxPH'
    b'5+HH8MclYVOUlIJotfBh0AmaY2vSwNypjGLWHyahHM7VKUqTlT45dgGgeJF+/Ej6kun5TyKQpEOIP/QKUXccekfFIcFUjCSx'
    b'i4NtNrfk6ISqJerMrlf0IXWwu73DL6Zikd3McWrx1kUcr3QoKp/xsKvDzR7Ki99aiUQ3hSvGUwJlNMuaM2pHl9RngVjcVPdZ'
    b'B5vgAzQvr/Bk1PlNUoVR0zoKKHCs6j5DWCVi+bkWom2h283Gp6qftU1gUvsn5E1CILI8DcqJx4FtdxR7Cazyx6M5rulEofzP'
    b'YH/+UNonvxivK4+krkkEgV9GqfbIQXiBlXd+0KiGnzSioWZczzJxnHvYsDrzSui2f3hWkUC2gHlg9k/dUvXowp64KkyZiKx7'
    b'TDj3zsf7jTmWhzVYVErdcq+E0FoAoYJ2P4QxUGnswKAXo1gvw1sxxkw2upklYmUxd/CZJHXdoBEkYEQUKSixic87kq4++COS'
    b'h5ba0n0FRDeoVZYTr1nMySBFOgRX6P6bz4ZIc5aaJVLVAwRoIg+1RtVFmzovxhYfpqbcAccvoJTKGcwne96oaBl+iD/A81pK'
    b'pR/bLJSaJO9/t8u53zrnql+oSZQ/M47sKP1vQ3OpLb6kHWDnziVbZocrz5zuPFZiuaM8+7qaAdVqlFmGGlEXTjuusTMDeMjy'
    b'aqN0bqQzSJxsza2IDkpcW8WG2qVqw6fgiRXiFBPRJph0Q/I4On9isLn1QZvcFfSABzxH4ONw9IE2BEcsAW8tmGU4rw5igNEE'
    b'ziuDsVSgkMkKKg+PANGUJgiSVltc1yz5RA0paocSa6ixoQ8U5cR7jTkZh7biqS4IKTgHpFWMOqWjznl/LppBIaqDnb/83jIj'
    b'e94nH9v04KMJJUtVEj9/EJD+kxB0Pp2S+d2GqgQI01c5j5nrEPQV1wNiZwkRzy0NEiktNEptIcT92pCuncJ0wpCqMM16LbrW'
    b'kAbQQ8sPTPZeJwuFAekuVPKazFY3XSGikG1FZnEhHKH3cxU13gUGqpQq+mi2oRPOZxCtDgy1jXaxwWFs5mRsdt5ns2a0SunJ'
    b'Zbjg0Iw6iUbn0KhDyy0STWHK2E0ti9p8J8P1CsqSuTOqjCRV2H6CmB6U28oUGrOnMNzqf2sPObrVqgcyqJ6XaJoD/vRJfgG1'
    b'rg8tFWcPd12wbQ/U3erUVmEc/4xmj/RTmj6EgeWkoYIgiQqMhhktLU+szLHgnniV+yFaqoRtEHd3gFOXTmW3ZAzVU3jVtvnx'
    b'YkyZuD3ycBTav3qlckGB1EVWtM/QYLXn+TrFQrNcf2qf5VR5DXF+zgCQSaQeMkVoNjgmcCxyAseirz5DUSrKLpl5YOMAb/E8'
    b'08nzHS/GQEV53PLHcgzUYrCipTqO3AVBEtVBASdYEKqN24WzdNDgCKw2hOJxDpqXTe/n7TT1uc9YmLSHR3hLdu7pEE1zwCoN'
    b'dqRQ0pogfHBUffDhIKMFoziYKIyYTUuejHjxiOG3izxWlyYk06x1+Sa/mQ+6tCTjmXa8GIwi801W6FXV4mVcctAN54917NyZ'
    b'l3JO5DG7FHVtb/5Y7Xt0DTqoOEbg1EZwFo8MqJUwPE+rHdTQGsgGxJYLn7UmrFkTAsGqE7hxrGxIJK1nOuzTW9rFJ1bhUB4e'
    b'gIa3+VtJNigUlOdchNGEefjJxjb6LAkcfIvhRZyk90mCAA3v0lC364tUKvnwJgJkaBVyUQVdPaEgCRMwuX09KctgJkhCDOcr'
    b'RBwVyFUQLLXHSvZR3YcyzQp3ALLmcCdbbwI180cItVWdno5ONKw+XlDihNCdkok/WI1cpHkBohmjSG5HvrdJMd7K8orGdqge'
    b'S2djjxk4OUDOwWO6ygkRY5bZUlTnDmIeidbqraGoJRQ1yfQTjspcAVeJktAfLaweGNozLISIY4s7ZzZr2FWtMj/WRJtSn1e1'
    b'bJhA+AJPHLe9JVnsJb8sAr0syp8VWyGmxPGbMH5LOciC8fsEZ50tNuCgP9sV1IonUauV+lx21Y6ttlqjn1aXmtdA4NLjO9ut'
    b'1zAoyVfzb46oOLShgruzLJzR4nOn0wsqeFoBzw1Vxc4opQSmv8oDwCOxnu2JGdjKUZpGFxnMLVfQtYVNRzZ9jac5Dfm3ariw'
    b'Iv4pJjDbk9U1KkxNJxmbfBJvCyVP0K48SRr9kbQsZi98ofpMUB0+lhAPUprAKMyT0XFS5nFGiZv6KDIPQL4NbCMokm1FP0cX'
    b'Hx7bhINR5aj2zlpQG9whqdB088zGBQP+U3UrL+WUWZDmDWz1shZ0rwZ07r7z1i3YYGKcAF491WyaeFO1oK4aduKpxCZkWDXk'
    b'coL76jFOGLbaRUveWBJLaDoVAKTRLn/KogCLOIpz5AT6FxH0LxA4LoKIu/TNnuWtWR/sMYqmlML3sPS+n553Bj774OVDMW8+'
    b'rldZICdPvXy9aKRaG/AfX+g4tEDKU/owSBEUH+rQ7Q83b9soclfFGhH5zTJinaXtARiaoe14Hrgmz23cf+TA//qRjrg0NFXa'
    b'uOgAihJEQbJu6G2e9cKpZogKKNOeuuurxSaT4BPLNiNb+lBkeyHldlkEfmAZSldlQ8H1EgQFeYYFg8Yt+J7YS3Os+9O/2VRU'
    b'AmsTYWcgcSViZQNzJOtwzZ5X3dmo9wvpd4ZAgkZtqxUWPiDJD4DJf/YUKe9xIqnH0Yyn+1nNy5i10ITVy84Lsdu7WRN53VXO'
    b'z1A9G8C45EL+qyHwVQ+GSvjEClHLOpg8Lcyzvu9XLfqvWk4faC44kuMVVlDChMY4s6kJ5iyXD6B6+ILVhxHED5cqlORkHLnI'
    b'UNhqER6N/jYgFBhVCpN6skDFdhapfhzkAA2R1yz9U66vGA9lrMce6TwvNP/3v//l8S//HwL4Iv8='
, validate=True))

files['data/ss2-5.json'] = decompress(b64decode(
    b'eNrNj7luwzAQRHt9xYI1lZjL0+nyAamMJIXggjpoKwikIJQrw/+eJWXAAHPUKQi8nV0MZ84VAJs/x8M4+Xf2ACxGrPXdW5wn'
    b'xtMuHj1qkzZ6kK3ErtsOFgfUXZDOSB8wuGBaj873aHpsO2+sMH7jTOhbo1qnnBRa2H71m8gKMz0R6UyPREJl3CXM9Ex0JiAc'
    b'p4/TEmmWfBUOfhnS3OQRoCELTrYg97yURCEJDjUWWq046H2Wrhs2n5brp43mYDio7GbT1SUHfPl/AS0Z3gK+/hBQ/xmwFsng'
    b'9vWOZWcm7pGViWxKVYj2e5t8pwtRpjZF61Tb/Vpxy8HR0Ybe2rC6VF9Q6Y7I'
, validate=True))

files['data/ss3-14.json'] = decompress(b64decode(
    b'eNqVVLtu3EAM7O8rBNXaROS+tOnyAa4MO8XBhU4n2RcEd0F0rgz/u8nVIg8ur0ghgBpS3OEMtW+7pmkvv07Pp/P4o/3StOtq'
    b'DbhP39fLue04ub6M6AOnEkzTBHOaorXjFOMSRuesh8M0HFK/TFM69gssc+iTtfN4XMLgejwcB0RMx3He+p2plc3RHUXgcviV'
    b'Qr+h97/zDxS9UUDh6fzz9brSe+g24Hm8zvy+z69Ns6cWXYNd45+6f6DYNVZAhsoGgaWuCQKCnkplO2M5ISuBEoCy1FFGYEMN'
    b'MRuJQdAaAjeshuFacAoj8GpX+5TBkmsvr9ci7R5IKyCGnr/d5ofER5ajMauJBCNsRyTu9Z7Nevxvs0yo3bKK5MQoCsjz0Z20'
    b'vjaLWKNmoKaWFJbHNlCVoiaswoedlhsVlN0xKdt3y5NiRygW9IVBLPpvhmWXfHHnjyXfFEu2/+2mJ3yI+Vvt+zJeC5+xrV0w'
    b'qVrHqC4pkXaybdLbGt6wSjteuahoZ1A6jOzwoCxW/d+yioIVBp0Vxjyc9uejRJF4oasWr9e2kRsMlQLMTNZamgFlKZIJtq/3'
    b'zFZfBy7Wjq8ENOjyItW3RzW/4zvy9o1iqZH1TJsZ0cO3McckkMuX5pDXdfe++wCW0DXB'
, validate=True))

files['data/ss3-15.json'] = decompress(b64decode(
    b'eNqdVMFOwzAMve8rop5bVNtJmnDjAzgh4DBxaGk1hlCH6Haa9u846WBTnEqIw7SXl1fPe8/ucaVUsfvabrZj+1HcqmKaqAJz'
    b'8z7txqIMl9Nbi8aGq77xusWeutfO6bY2znVN21tNvbfaIHbA3w5M03rfdIMjp80wkMGhGUh7muuNXIoiumcEJsI7htpF+MCw'
    b'juiR0ZEBw+34edhPfLblTGza/RDO63hUas0lSgWlwpcypSihUFJNVqUlZRJKSwpAcpSlbEIZSUHkInW+KXaH/dmMNc6VY/+u'
    b'VJ719dwA8BXwHei5Blj+sApcKHaK/j79x9+KpMEVSjsFx41UGfeELvwDQdrMwzbXDOVI9qLyGWPzJKCMxcvwhCw4bhajugTw'
    b'kxb438TwKjWE6+QuaT1n0pq3ZzGu4FDzh4Ft8joQwxjaleYIHWb20Adn04fZBRR7F4YiI4Q6FdpcSaSc1Mn9jlMBYitDEqmU'
    b'cjMelekbgmhhKKXSzD+/OC9uHgsMI8Fa5JCQTaSw82wRxbfCaXVafQMmtRHX'
, validate=True))

files['data/ss5-56.json'] = decompress(b64decode(
    b'eNqVWT1vXDcQ7P0rDlfrJW/5zXT5AakOSQrBxUmWbQWBFERyZei/h7M8wRBnVKSQ9G6Pj1wud2dmqe8fDofj47/3X+4fzn8f'
    b'fzkcn57ylstPfz09Phyv8OXT13PIBV+VTzHUmxz2cw+f727Lbann9qnt2VIq/bbb3st5r9lu+7nu8e6mn9Nt+NzG0GGON3O+'
    b'hzFV9qff8FT88dfxGHL359N4nk+/j6fv42E83j/88+35aXw2f3dYvpyf72C49o+Hw/WY5OpgafyEj1dvjJuF8asvVm1s4yfT'
    b'+x0zr0Pt6tAWW8VgW18PYyXbF2uImGIxZozehaOBfApFjcUEq6MbYhLX5TtcXYfGfXxD/mOnUcY0rqGOEV6RBzHhF00chbdj'
    b'Wtrr2CotNA5qPbyt8omkHevQyDAClVZ/cE5xjWgaTor3MSuFZIysNHI4GlZrGp6mshobhkdxehuNzTioda/Z4NU6dENO5DV+'
    b'OYqkgpG2lf39pKqHnM1jX7nIVKHAJM+JLIK4qayipCo4rfUIbThgHAGPIcNCVgiQOIkcAChaaqADABXlOFjaaOWaikjK1Z/O'
    b'9WCoh52KaVgThbOJ2kdGx49uunxzfPz2fAHYa4QQZ5M6SmSOTsg2T6OZJBnx2GfFZHgzPC+7I8p4GC8VvDW+LOMzHEO+AkaS'
    b'h3zY8cKwlzqLqaBK8LnP7VUvW8Oxo6iGAS9jtfG5hhnpGl+zs12S3zOt+dFU/IwvK2argLXxd9bi2PKLE8wf/49gTpf0OKYj'
    b'JcjKO6dLjaixCvkRHCIux+gsUlxgdBJ4iEkZkJIiDpm4OBHyNFTlfuI0BcMF8gkUsxYoDpoAAunTFJVmwXkUOsfydSQyQ5U2'
    b'ozboRdCjCicyNRFrmKB85yLCMViZ3lGB5P/Kl6dp4xwLSgYEL3saGBnWKLtQvpnEigqxl2EiZkoCm7IkJqcrQsHNqSlFgaxp'
    b'PRIHJ8ocrKbkjqIg7KFpDbOaAXAbMQ7gjbJn07HZZKrloFyLXRGZOYiux1NNBRKc15VwWUNbpe4YGCFKNXscaQZ3ax0LDBYx'
    b'dzVAg9sO8lmNjvRNwIWtO2sKglpSxwAAI7woSjyC8Oh119OkvfxoowKxbZTDewwMNm1e2dBT4FUwH1ZIr/QaJq06zeZJ0PUH'
    b'o3oCpzJpFQIWtApKBdY4e4bJnoBokGQuF7egQYFoYM3YL6wfX5kdzJ0vcFD7jFmcPIcKb0Bs+A4dPl5sHpPxoe+TyDdkarcf'
    b'BPynIODZEr7b4Xkdvgn06SI8j/ZzOApmIUGK/aSohHqSkvpNWp4u0lOt5lkcVhmwASPG8Dcofbpgh5oGyovr2RGMMrzIpsHW'
    b'/gLLIQHUckgw1syIHKFSVdJl4loluENyblVBWF1Xc6FGsBZlN+2JlwVQsAu1S24OSus00QtMpCDCLkhzBRWlKAxupBnMC0TR'
    b'6TrUK4daAtw8kDGIHgmYQKs7Avd1aAeMMDdlj/g6VjQvYN2trxP0LgjadpxWISu2RcJyF4rP9rhgwIWboF0aDc6C3jrOq7EP'
    b'UwezXbKW7WhliGKdI3NcuwGgsqo/866l8OTJWxulQ0yIiyRurgy91KihrK6UaCx6RWIr85ZaqV4TN1WmbhV8LOk8l8iMXOCJ'
    b'QPEHJfJt0xZMKWpDi7I13rS3sGvhgpJoBlAES1OULaOUKzXKcdxZ8CmZcz8Vr4HEjbbtN3fGg7G9yis2iAOydsggatd2tZ7h'
    b'TLbOZyIbF7cK90CCHLspHMnpVGT0kmtHhSabWNBh3tQNFVtBVhwPl9smbn796pbSA8VWutoiAxi0VeYrTShbyiX0M8wXBmyl'
    b'bXve8XkXV8dcxsVFGmFMUVLDoEwyJ68zcqYeElexlEp+s5P56qoppoc+LbqrIIwBp1IKuKjNbIbDXLLe2xQGGRcsZK4TQ4lH'
    b'exO8YmBXvpX0xN1pL5AtpFqibHUN6poRFx1OpX9DlKla32swmisAV+7ILJd6TivoKQz6yJLDl7ex/i8R4IVrfb/pcima/a7V'
    b'xSO+8J4XHYhBaBoknaEFNPRr1pyaved5+fDy4T8HxqVX'
, validate=True))

files['data/ss5-63.json'] = decompress(b64decode(
    b'eNqVWD1vXDcQ7PUrDqr1Ai6/mS4/IFWQpDBcnCzJURDIQWRXhv97OMuHBOGMihR3eLfHt+Qud2eG/Hpzudx++uv54/PL9Y/b'
    b'7y+3r6/lqOm7318/vdze4c/X366xVPx1f43x6UNPMbVryuOxpvH0kO9DzeWhlXg/6lN4SPH6wdJDCBZyHY/Xmkp9KNGsPS1/'
    b'L9NV8acf51NN/vjDfIw1+PNP83k9/Tyfvs6H+fj88ueXz6/zt/m70/Lx+vkRhnf+83J5N53cXeLdpb2/+4/p6PMzNqPlabS4'
    b'Wdv8Y7cdhvdtkNngencLo+V9bIz4MjIHfKXNHH1pdbcWWPfYYp1z7kOnLVISYlcBW/BIdq/TSDHMVe0rPdL8FDLCmjiNsG7G'
    b'hKCSmupIIqohMpVoCwbeDps1BzH9rCX2OVef98WnOVGmxQesYJ9nuhSxz+Btfz+j2jplz/O0b1+eQe1eM8ptsxXzaqP5kypL'
    b'JD8KB4UiRe1QqKsx9u0vDRtICZSdleae5j2EGjjUI6Mk8l4SucLauYlpYFYDj+KFxlU9k132uGpDD5IHRLCXUEFe2BpEZeB9'
    b'2oMWRVqw1rj7bKouUVeFfPpE5b0bz/9uP335fKLquzi8oI5VKADMOV1YRW7zXZRlW1havMHmGpGnOu01rhcnll+wpXW+X8uK'
    b'2Npqqb66tUSUF5Zyfgyx9gVkBzAu21nF6BlASQWczVG1L7xALxbvsmmbK2hhJcf3AiUJpGvwgPnL2o52zolKbmXlKCIkxDTB'
    b'cubjm1POL/+fchaV7KWxWo4KBrkkFPcsUC9rLpFQ4l73LXfS2StmKLzvaiJsBlOWaC6USuUenIwjeEnBLWGIR57FNFEQVZHs'
    b'kRVVMQBJpkGQDKFOIHtIaUgHYBtSDG5sYrWMdmgkhlu0aJZ8IfKyrzQ2VL3iasZFdIkYi3YKgi8Il73zaPuhAJjYHIZJrCQR'
    b'qmMloZ3zDaE1YIbeRwFVsYGZsB49pgKlgUmJshIXqOy72lltVMWA2H5aKBQAJRr4d5QuZNG+UgdEUhvONLL8uKhzVLTiAq4I'
    b'rhJac0i9g10te16Sp3AvtjiW37dIDBUK+QBC+oeEbM3sWqMtHncqaWsW+EwnBB+lnMSTF40A2l2jxtPTscgrn5LEKSSszQHF'
    b'uKB3UEEOQWVgaHAviMbJpzvctvlCDyftuTrx6RfjxZMnMBdWhMIFiZ0cvKprASL4Ds0GGOn2L439KmhsHbXepDFZYAiDGgmp'
    b'y0H0YVJHmbqPhCSgTjqwXwSZyG0dopSjLK695Zz1qWaPlpVERSkTvvuy2p4AbCaJ5CWbWCI22aMH8tWDsrY94B7FQePoXm9K'
    b'/3eSB1HgeUfptSKGNkYEE1Kie2C72zG3rBchMAShFXGCHi4idyPKm/kETdCEyKhKiw1aaVeQOIaQ6RZmVIPcBmPlYyGKmrXg'
    b'pRjEuXIoSWCBdF9Qx3pnfwt82kdm6GQclIIwKJvKFxnT8zABy8bnOIdKxntvCPK8xBEt2VzDCsGMGtnX3Lu49jDHANpQAygb'
    b'S2Zg99HIiavmyqOxf9Sv5gBHoThbCKFrVJmTbNzOLrpQ337yIrlmaV3iUKI7Iqx0rFhHN7J6gXLnOJXTFnp9RaUQK9VXanrV'
    b'Dgq8jiGgxnGRt9BhiV1gdTw2gYiVpub3XQUEtldx2jaIisPUlQnHDI6tBLlO4AJ0kQk6MBnUJV1vmeuSQS1YVH2iIboJKWvs'
    b'1oMLvOSup4OsYaYq6tBprrLZtd8mxCT7UjRK6Opir0pdapDblWq8enHx4K4yAsk9aGyT/NA8QlNkwkgHZcjhuVaplOgmL04N'
    b'SpNPo1VBubWu6NtcrrCK8XseChAIk9jqWyX4YBUTn/YghWghXjVV7rexGsoOo9Qsfd16U0p6E1d8Bu1iiTI1FslSkY0o54SC'
    b'ObjLR14K4K3Di+GEYk6OOBAYjovmpxecAcxvt6rfxiFU6NJRvG6xaVgJ1K7n2JrfLGNsTycPW/ev6lgFp93HgDGH3wp+u/l2'
    b'8zc/+ZOi'
, validate=True))

digests = {'bounds.py': 'bdaf5fa5ad4ab7693e714ad960987d881f096acc72af936dd7e7406727699810', 'finite.py': '277ff7be7df6d81c6694e0de8b01449a11375e718aec4215e90d798ac2679d8c', 'schemes.py': 'be1ed0b3cfbaae637e228970e5c77f3836831f1cb12eb9b19613bda0d00d7767', 'verify.py': '7c8153024dadc2a2dbcb76db4bdc743719c91ebc80d1cbf7fc4e8909d504a984', 'sample.txt': 'e814be6e2a316f83598a3f2b64b3f46c751f26f9a5373713cb54a1df900e6811', 'paper.tex': '762931860ceb6c73c4b9403bc1bbd9b13f38434350a06a909226f4ed4c36b2a0', 'data/projections.json': '9f0e7ed54afe8ac9a92af407c08d3b84d116d961e54b6227eb273949a12e9a03', 'data/ss2-5.json': '267724d3de4ed570d72e7b3a675b08ca0cc7d0e0743cea592885d40e7ad35c1f', 'data/ss3-14.json': '8f8becfb0edec56ef4724af01e5f68dedd99068e977a2856c54686e62a46ba7d', 'data/ss3-15.json': '8d0436b62beb8abd71674406c09fa79755d6acb6a52a463f51695e3ae627220f', 'data/ss5-56.json': '6ce70a77ed66c908741bd5d48d2e7d1e7126bd85a64850764dc83b8668a8970c', 'data/ss5-63.json': '57fd9f639a6a656f7cd2214893f5a7f081f3a109735d23f1dcd95572359abf25'}


def main(args):
    if not __debug__:
        raise RuntimeError("Enable assertions by running Python without -O.")
    for name, digest in digests.items():
        if sha256(files[name]).hexdigest() != digest:
            raise ValueError(f"Embedded file changed: {name}")
    if args == ['--data']:
        print(json.dumps({Path(k).name: json.loads(v) for k,v in files.items()
                          if k.startswith('data/')}, ensure_ascii=True, sort_keys=True))
        return 0
    if args and args[0] != '--bounds':
        sys.exit("Use no arguments, --data, or --bounds followed by calculator arguments.")
    entry = "bounds.py" if args else "verify.py"
    with TemporaryDirectory(prefix="ssn-v1-") as work:
        (Path(work) / 'data').mkdir()
        for name, data in files.items():
            (Path(work) / name).write_bytes(data)
        return subprocess.run([sys.executable, "-IB", entry, *args[1:]], cwd=work).returncode


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
