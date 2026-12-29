#!/usr/bin/env python3
"""Finite consistency checks for the rectangular lower bound.

Use python3 -IB check_rectangular.py. All calculations are exact, with no external packages.
"""
from itertools import product, combinations

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def rank(xs):
    pivots = {}
    for u in xs:
        while u:
            j = u.bit_length()
            if j in pivots:
                u ^= pivots[j]
            else:
                pivots[j] = u
                break
    return len(pivots)


def subspaces(d):
    # Unique RREF bases in binary coordinates.
    for k in range(d + 1):
        for piv in combinations(range(d), k):
            cells = [(i, j) for i in range(k) for j in range(piv[i]+1, d) if j not in piv]
            for mask in range(1 << len(cells)):
                base = [1 << j for j in piv]
                for bit, (i, j) in enumerate(cells):
                    base[i] |= ((mask >> bit) & 1) << j
                yield base


def rows(x, n, m):
    return [(x >> (i*m)) & ((1 << m)-1) for i in range(n)]


def sym_images(x, n, m):
    a = rows(x, n, m)
    return [v << (m*i) for i,v in enumerate(a)] + [
        (a[i] << (m*j)) ^ (a[j] << (m*i)) for i,j in combinations(range(n),2)]


def check_subspaces():
    for n,m,total in [(2,1,5),(2,2,67),(2,3,2825),(3,1,16),(3,2,2825),(4,1,67)]:
        cnt = effective = gap = 0
        for U in subspaces(n*m):
            cnt += 1
            if rank(row for x in U for row in rows(x,n,m)) < m:
                continue
            effective += 1
            b = len(U)
            d = rank(z for x in U for z in sym_images(x,n,m))
            if d < n*m:
                gap += 1
                assert d-b >= 2*n-2
            rhs = 2*b-m+n-2+int(b<n*m)
            if d < n*m or n*m-b >= n-1 or n == 2:
                assert b+d-m >= rhs
            # Explicit general upper bounds via entries, columns, or a right basis.
            assert rhs <= min(n*n*m,n*(n+1)//2*m,n*b*m)
        assert cnt == total
        print(f"F2 {n}x{m}: {cnt} subspaces, {effective} full row span, {gap} deficient output span")


def check_one_column():
    # Test the delicate h=2 and h=3, e=1 cases with the entire linear map
    # A -> (A*x_j mod P)_j, not just its top block.
    for n,h in [(4,2),(5,3)]:
        cnt = 0
        for V in subspaces(n):
            if len(V) != h:
                continue
            mats = [sym_images(x,n,1) for x in V]
            for p in range(1 << n):
                def reduce_mod_p(x):
                    return min(x,x^p)
                flat = [sum(reduce_mod_p(y) << (j*n) for j,y in enumerate(image))
                        for image in zip(*mats)]
                value = rank(flat)
                e = int(p != 0)
                assert value >= n*h-h*(h-1)//2-h*e >= 2*h+n-2-e
                cnt += 1
        print(f"F2 one column n={n}, h={h}: {cnt} projected left flattenings")


def orthogonal_basis(equations, size):
    """Basis of the binary kernel in packed coordinates."""
    kernel = [1 << i for i in range(size)]
    for eq in equations:
        pivot = next((v for v in kernel if (v & eq).bit_count() % 2), None)
        if pivot is None:
            continue
        kernel = [v ^ pivot if (v & eq).bit_count() % 2 else v
                  for v in kernel if v != pivot]
    return kernel


def check_proper_outputs():
    # If X annihilates all products, U lies in (S_n X)^perp.
    # Enumerate spaces in this smaller ambient space, then deduplicate.
    for n, q, count in [(2, 2, 6), (3, 2, 42), (2, 3, 294), (3, 3, 14154)]:
        size = n*q
        spaces = {}
        for x in range(1, 1 << size):
            s = rank(rows(x, n, q))
            if s < 2:
                continue  # Full row span rules out rank-one annihilators.
            equations = sym_images(x, n, q)
            ker = orthogonal_basis(equations, size)
            assert len(ker) == size - n*s + s*(s-1)//2 == rank(ker)
            assert all((u & a).bit_count() % 2 == 0 for u in ker for a in equations)
            lift = [0]
            for u in ker:
                lift += [z ^ u for z in lift]
            for basis in subspaces(len(ker)):
                U = [lift[z] for z in basis]
                if rank(t for y in U for t in rows(y, n, q)) < q:
                    continue
                span = [0]
                for y in U:
                    span += [z ^ y for z in span]
                key = tuple(sorted(span))
                b = len(U)
                d = rank(t for y in U for t in sym_images(y, n, q))
                assert d < size and d - b >= 2*n - 2
                if q == 2:
                    assert b == 1 and d == 2*n - 1
                else:
                    bound = 2*b - q + 3*n - 3
                    # Upper bound by computing each right basis vector separately.
                    assert bound <= sum(rank(sym_images(y, n, q)) for y in U)
                if s == 2:
                    # First two columns after normalizing X amount to B applied
                    # to a basis of row(X). The image must be one-dimensional.
                    a, c = next((a, c) for a, c in combinations(rows(x, n, q), 2)
                                if a and c and a != c)
                    def block(y):
                        return sum(((z & t).bit_count() % 2) << (2*i+j)
                                   for i,z in enumerate(rows(y, n, q))
                                   for j,t in enumerate((a, c)))
                    assert rank(block(y) for y in U) == 1
                    assert rank(block(y) for u in U for y in sym_images(u, n, q)) == 2*n-1
                spaces[key] = (b, d, min(s, spaces.get(key, (0, 0, s))[2]))
        assert len(spaces) == count
        for b, d, minimum in spaces.values():
            if minimum >= 3:
                # A rank drop over an extension is possible in general. Here
                # every such annihilator space is a line of nonsingular matrices.
                assert size - d == 1 and d - b >= 3*n - 4
        print(f"F2 {n}x{q}: {len(spaces)} distinct full-row spaces with proper output")


def check_eleven_products():
    # Compare bilinear coefficients over Z, using the 6 x 4 basis pairs.
    pairs = list(combinations(range(3), 2))
    for a, b in [(0, 0), (1, 1), (2, 2), *pairs]:
        A = [[int((i, j) in [(a, b), (b, a)]) for j in range(3)] for i in range(3)]
        for t in range(4):
            scalar = int(t == 0)
            u = [int(i + 1 == t) for i in range(3)]
            B = [[scalar*int(i == 0), scalar*int(i == 1), u[i]] for i in range(3)]
            five = {(i, j): scalar*A[i][j] for j in range(2) for i in range(j, 3)}
            three = {(i, j): A[i][j]*(u[i]+u[j]) for i, j in pairs}
            diag = [(A[i][i] - sum(A[i][j] for j in range(3) if j != i))*u[i]
                    for i in range(3)]
            assert len(five) + len(three) + len(diag) == 11
            for i in range(3):
                result = [five[max(i, j), min(i, j)] for j in range(2)]
                result.append(diag[i]+sum(v for ij,v in three.items() if i in ij))
                assert result == [sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)]
    print("Eleven products: all 6 x 4 x 9 coefficients agree over Z")


def check_counts():
    for n in range(3,401):
        for h in range(1,n-1):
            # Worst allowed quotient for one column, and smallest row span
            # in each other branch. All differences are monotone thereafter.
            e = n-h-1
            if h == 1:
                for k in [1,2,3]:
                    assert n*k-e >= 2*k+n-2-e
            else:
                assert n*h-h*(h-1)//2-h*e >= 2*h+n-2-e
                assert 2*(n-h-1)-(n-h) >= 0
        for delta in range(n-1):
            c = n-2 if not delta else n-1-delta
            assert 1 <= c <= n-2 and n-c > delta
            assert n-2 >= c and n-2-delta+1 >= c
            b = n*n-delta
            assert b+n*n-n+c == 2*b-n+n-2+int(delta>0)
    print("Induction arithmetic: n=3..400, all allowed column dimensions and small codimensions")


if __name__ == "__main__":
    check_counts()
    check_subspaces()
    check_one_column()
    check_proper_outputs()
    check_eleven_products()
    print("PASS. Finite checks only. These do not prove the rank theorem or establish priority.")

