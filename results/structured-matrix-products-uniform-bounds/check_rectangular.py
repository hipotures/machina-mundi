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
                assert d-b >= n-1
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
    print("PASS. Finite checks only. These do not prove the rank theorem or establish priority.")

