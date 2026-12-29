"""Exact checks for the binary bound R_2(n) >= n^2 + n(n+1)/2, n >= 5.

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
