#!/usr/bin/env python3
"""Component checks for two arbitrary coefficient patterns. Standard library only, no search."""
from itertools import product, combinations

if not __debug__:
    raise RuntimeError("Enable assertions.")


def span(rows, p):
    """Canonical reduced basis. Return a tuple of rows."""
    basis = {}
    for a in rows:
        a = [v % p for v in a]
        for j in sorted(basis):
            if a[j]:
                a = [(x - a[j]*y) % p for x, y in zip(a, basis[j])]
        if not any(a):
            continue
        j = next(i for i, v in enumerate(a) if v)
        factor = pow(a[j], -1, p)
        a = [(x * factor) % p for x in a]
        for k, b in basis.items():
            if b[j]:
                basis[k] = [(x - b[j]*y) % p for x, y in zip(b, a)]
        basis[j] = a
    return tuple(tuple(basis[k]) for k in sorted(basis))


def unit(n, i, j):
    return [[int(r == i and c == j) for c in range(n)] for r in range(n)]


def basis(n, sigma):
    matrices = [unit(n, i, i) for i in range(n)]
    for (i, j), s in zip(combinations(range(n), 2), sigma, strict=True):
        a = unit(n, i, j)
        a[j][i] = s
        matrices.append(a)
    return matrices


def entries(A):
    return tuple((i, j, x) for i, row in enumerate(A)
                 for j, x in enumerate(row) if x)


def pair_product(A, B):
    """Sparse product, including all entries in the first column."""
    return tuple((i, l, a*b) for i, j, a in A for k, l, b in B if j == k)


def check_family(n, p, left, right):
    # Right basis for the first-row restriction, including forced lower entries.
    star = [right[0]] + right[n:2*n-1]
    assert len(star) == n
    assert len(span([[A[i][0] for i in range(n)] for A in left], p)) == n
    for i in (0, 1):
        assert len(span([B[i] for B in right], p)) == n
    # Compare <X, A B(b)> with (A e_1)^t X b on every basis triple
    # (A,b,X) with X e_1=0. Only output columns 1..n-1 survive (zero-based).
    for A in left:
        for j, B in enumerate(star):
            actual = {(r, c): value % p for r, c, value in pair_product(entries(A), entries(B))
                      if c and value % p}
            expected = {(r, j): A[r][0] % p for r in range(n) if j and A[r][0] % p}
            assert actual == expected
    # Directly compare the row spaces for a nontrivial X with first column zero.
    X = [[(i*j+i+j*j+1) % p if j else 0 for j in range(n)] for i in range(n)]
    cross = [[sum(x*X[i][j] for i, j, x in pair_product(entries(A), entries(B))) % p
              for B in star] for A in left]
    assert span(cross, p) == span(X, p)


def check_slice_two():
    for p in (2, 3, 5):
        for s, t in product(range(1, p), repeat=2):
            a, b = basis(2, (s,)), basis(2, (t,))
            tab = [[pair_product(entries(A), entries(B)) for B in b] for A in a]
            for x in product(range(p), repeat=4):
                if not any(x):
                    continue
                C = [[sum(v*x[2*i+j] for i,j,v in cell) for cell in row] for row in tab]
                assert len(span(C, p)) >= 2
    print("Every nonzero size-two slice, all coefficient pairs over F2, F3, F5: PASS")


def check_curve(n, p, sigma):
    pairs = list(combinations(range(n), 2))
    E = [unit(n, i, i) for i in range(2)]
    F = basis(n, sigma)[n]
    for z in range(p):
        u, v = [1,sigma[0]*z]+[0]*(n-2), [1,z]+[0]*(n-2)
        A = [[a*b % p for b in v] for a in u]
        assert all((A[j][i]-t*A[i][j])%p == 0 for (i,j), t in zip(pairs, sigma))
        assert all(A[i][j] == (E[0][i][j]+z*F[i][j]+sigma[0]*z*z*E[1][i][j]) % p
                   for i in range(n) for j in range(n))


def run():
    check_slice_two()
    for n, p, choices in [(4,3,(1,-1)), (3,5,(1,2,3,4)), (4,2,(1,))]:
        patterns = list(product(choices, repeat=n*(n-1)//2))
        tables = [basis(n, s) for s in patterns]
        for s in patterns:
            check_curve(n, p, s)
        for left, right in product(tables, repeat=2):
            check_family(n,p,left,right)
        print(f"n={n} F{p}: {len(patterns)**2} ordered pairs. Curve, evaluation, restriction and row-space checks PASS")
    for n in range(2, 301):
        N = n*(n+1)//2
        for h in range(2, n-1):
            k = N - (n-h)*(n-h+1)//2
            assert k - 2*(n-2) - h*(h+1)//2 == (h-2)*(n-2-h) >= 0
    print("Dimension estimate through n=300: PASS")
    print("These checks address local identities. The infinite-field argument and the rank bound require the proof.")


if __name__ == "__main__":
    run()
