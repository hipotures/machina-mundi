#!/usr/bin/env python3
"""Check the per-column polynomial identity and the nonprincipal example."""
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions.")


def check_coefficients():
    # Cleared products each have degree <= 3 in l after reconstruction.
    # Four distinct evaluations give equality over Z[l] for each coefficient.
    for i, j, l in product(range(3), range(3), (-1, 0, 1, 2)):
        a,b,c = (int(i==k) for k in range(3))
        u,v,w = (int(j==k) for k in range(3))
        D = 1-l
        F = D*(a-b)*(u+v)
        G = D*b*(u+(1+l)*v+w)
        p = D*(a-(1+l)*b+l*c)*v
        q = (c-b)*(l*v+w)
        r = (b-l*c)*(v+w)
        h = l*q+r
        got = (F+G-p-h,G-h,p+h,q+r)
        expected = (a*u+l*b*v,b*u+l*c*v,a*v+b*w,b*v+c*w)
        assert got == tuple(D*x for x in expected)
    print("Z[lambda]: 36 bilinear coefficients, degree <= 3, four evaluation points each.")


def mul(x,y):
    # F2[e,f]/(e^2,ef,f^2), encoded as 1,e,f from low to high bits.
    return ((x if y&1 else 0) ^ ((y&6) if x&1 else 0))


def calculate(a,b,c,u,v,w,V,W):
    # First column is (u,e*v+f*V), the remaining ones are (v,w),(V,W).
    m = mul
    F = m(a^b,u^v^V)
    G = m(b,u^m(3,v)^w^m(5,V)^W)
    out = [F^G,G]
    for l,x,y in [(2,v,w),(4,V,W)]:
        inv = 1^l
        assert m(inv,inv)==1
        p = m(a^m(1^l,b)^m(l,c),x)
        q = m(m(inv,c^b),m(l,x)^y)
        r = m(m(inv,b^m(l,c)),x^y)
        h = m(l,q)^r
        out[0] ^= p^h
        out[1] ^= h
        out.extend((p^h,q^r))
    return out


def check_nonprincipal():
    m = mul
    ideal = {0,2,4,6}
    assert all({m(t,g) for t in range(8)} != ideal for g in range(8))
    # Basis tests with all choices of scalar amplitudes plus dense examples.
    tests = []
    for i,j,x,y in product(range(3),range(5),range(8),range(8)):
        tests.append([x*(k==i) for k in range(3)]+[y*(k==j) for k in range(5)])
    from random import Random
    rng = Random(29)
    tests.extend([[rng.randrange(8) for _ in range(8)] for _ in range(4096)])
    for a,b,c,u,v,w,V,W in tests:
        target = []
        for x,y in [(u,m(2,v)^m(4,V)),(v,w),(V,W)]:
            target.extend((m(a,x)^m(b,y),m(b,x)^m(c,y)))
        assert calculate(a,b,c,u,v,w,V,W)==target
    print(f"Nonprincipal ideal (e,f), m=3, 8 products: {len(tests)} tests passed.")


if __name__ == "__main__":
    check_coefficients()
    check_nonprincipal()
