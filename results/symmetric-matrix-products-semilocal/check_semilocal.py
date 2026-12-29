#!/usr/bin/env python3
"""Check the two shared products and the ring examples. Standard library only."""
from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("Enable assertions.")


def basis(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def check_coefficients():
    # The correction for each column is additive, so one column and
    # the u term suffice. Multiply every output by D before expanding.
    # Degrees in t, s, h are at most 3, 3, 1 respectively. An integer
    # polynomial vanishing on this entire grid is identically zero.
    grid = range(-1, 3)
    for (a, b, c), (u, v, w), t, s, h in product(basis(3), basis(3), grid, grid, (0, 1)):
        D = s - t
        lam = t*s*h
        F = D*(a-t*b)*(u+t*h*v)
        G = D*b*(u+h*((t+s)*v+w))
        p = D*(a-(t+s)*b+t*s*c)*v
        q = (s*c-b)*(t*v+w)
        r = (b-t*c)*(s*v+w)
        Y = t*q+s*r
        assert Y == D*(((t+s)*b-t*s*c)*v+b*w)
        Z = G-h*Y
        got = (t*Z+F-t*h*p, Z, p+Y, q+r)
        expected = (a*u+lam*b*v, b*u+lam*c*v, a*v+b*w, b*v+c*w)
        assert got == tuple(D*x for x in expected)
    print("Z[t,s,h]: all 36 cleared coefficients on a 4 x 4 x 2 grid.")


def det(X):
    a, b, c, d = X
    return a*d-b*c


def mm(A, B, n):
    a, b, c, d = A
    e, f, g, h = B
    return tuple(v % n for v in (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h))


def local_changes(p):
    # For p=2,3 find the two multipliers L,N of Lemma 2.1 by
    # inverting the action on the desired normal forms.
    gl = [A for A in product(range(p), repeat=4) if det(A) % p]

    def inv(X):
        a, b, c, d = X
        z = pow(det(X), -1, p)
        return tuple(v*z % p for v in (d, -b, -c, a))

    forms = [(0, 0, 1, 0)]
    if p == 3:
        forms.append((0, 1, 1, 0))  # -ell = 1 for ell = 2.
    changes = {}
    for L, N, form in product(gl, gl, forms):
        H = mm(mm(inv(L), form, p), inv(N), p)
        assert mm(mm(L, H, p), N, p) == form
        changes[H] = (L, N)
    return changes


def check_normalization():
    # Z/12 has residue fields F2 and F3 and a nonzero radical.
    # Include every primitive H of width 2, even if it has no unit entry.
    r2, r3 = local_changes(2), local_changes(3)
    good = bad = without_unit = 0
    for H in product(range(12), repeat=4):
        if gcd(12, *H) != 1:
            continue
        H2 = tuple(v % 2 for v in H)
        H3 = tuple(v % 3 for v in H)
        assert H3 in r3
        assert (H2 in r2) == (det(H) % 2 == 0)
        if H2 not in r2:
            bad += 1
            continue
        good += 1
        without_unit += int(all(gcd(v, 12) != 1 for v in H))

        def lift(A, B):
            return tuple((3*x + 4*y) % 6 for x, y in zip(A, B))

        L, N = (lift(A, B) for A, B in zip(r2[H2], r3[H3]))
        X = mm(mm(L, H, 12), N, 12)
        a, b, d, e = X
        delta = d*b-a*e
        assert gcd(det(L)*det(N)*d*(d+delta), 12) == 1
        z = pow(d, -1, 12)
        lam = -delta*z % 12
        assert gcd(1-lam, 12) == 1
        cleared = mm(mm((1, -a*z, 0, z), X, 12), (1, -z*e, 0, 1), 12)
        assert cleared == (0, -lam % 12, 1, 0)
    assert (good, bad) == (9*80*16, 6*80*16)
    assert without_unit > 0
    print(f"Z/12: {good} normalized ({without_unit} with no unit entry), {bad} binary exceptions.")


def check_binary_polynomials():
    # F2[x] coefficients in increasing order of degree, packed in bits.
    def times(f, g):
        y = 0
        while f:
            if f & 1:
                y ^= g
            g <<= 1
            f >>= 1
        return y

    t, s = 2, 3  # x and x+1
    assert (s ^ t) == 1
    good = set()
    for h in range(256):
        lam = times(times(t, s), h)
        good.add(lam)
        for (a, b, c), (u, v, w) in product(basis(3), repeat=2):
            F = times(a ^ t*b, u ^ times(t, h)*v)
            G = times(b, u ^ times(h, v ^ w))
            p = (a ^ b ^ times(t, s)*c)*v
            q = times(s*c ^ b, t*v ^ w)
            r = times(b ^ t*c, s*v ^ w)
            Y = times(t, q) ^ times(s, r)
            Z = G ^ times(h, Y)
            assert (times(t, Z) ^ F ^ times(times(t, h), p), Z, p ^ Y, q ^ r) == (
                a*u ^ lam*b*v, b*u ^ lam*c*v, a*v ^ b*w, b*v ^ c*w)
    # D(0) is its low bit and D(1) is the parity of all its bits.
    assert good == {D for D in range(1024) if not (D & 1) and not (D.bit_count() & 1)}
    print("F2[x]: 1024 polynomials of degree below 10 including zero, 256 saving cases.")


def mul(x,y):
    # F2[e,f]/(e^2,ef,f^2), encoded as 1,e,f from low to high bits.
    return ((x if y&1 else 0) ^ ((y&6) if x&1 else 0))


def calculate(a,b,c,u,v,w,V,W):
    # Here t=h=1, s=l, and 1/(s-t)=1+l.
    # First column is (u,e*v+f*V), the remaining ones are (v,w),(V,W).
    m = mul
    F = m(a^b,u^v^V)
    G = m(b,u^m(3,v)^w^m(5,V)^W)
    out = [F^G,G]
    for l,x,y in [(2,v,w),(4,V,W)]:
        inv = 1^l
        assert m(inv,inv)==1
        p = m(a^m(1^l,b)^m(l,c),x)
        q = m(m(inv,m(l,c)^b),x^y)
        r = m(m(inv,b^c),m(l,x)^y)
        h = q^m(l,r)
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
    check_normalization()
    check_binary_polynomials()
    check_nonprincipal()
