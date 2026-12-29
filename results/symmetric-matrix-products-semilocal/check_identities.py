#!/usr/bin/env python3
"""Independent coefficient checks. Use python3 -IB check_identities.py."""
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions.")


def mul4(x,y):
    # F4 = F2[z]/(z^2 + z + 1), low bit is the constant coefficient.
    z = (x if y&1 else 0) ^ ((x<<1) if y&2 else 0)
    return z^7 if z&4 else z


def check_f4():
    m = mul4
    s,t = 2,3
    assert m(s,t)==1 and (s^t)==1
    for a,b,c,u,v,w in product(range(4),repeat=6):
        def pair(z):
            return m(a^m(z,b),u^m(z,v)),m(c^m(z,b),w^m(z,v))
        P,Q = pair(s)
        P1,Q1 = pair(t)
        T = m(b,u^w^v)
        assert (m(t,P)^m(s,P1),P^P1^T,Q^Q1^T,m(t,Q)^m(s,Q1)) == (
            m(a,u)^m(b,v),m(a,v)^m(b,w),m(b,u)^m(c,v),m(b,v)^m(c,w))
        reed = (m(m(t,a)^b,u^m(s,v)), m(a^m(t,b),m(s,u)^v),
                m(m(t,b)^c,v^m(s,w)), m(b^m(t,c),m(s,v)^w),m(b,m(s,u^v^w)))
        assert reed == (m(t,P),m(s,P1),m(s,Q1),m(t,Q),m(s,T))
        l = s
        alpha = m(l,l)
        bp,cp, vp,wp = m(l,b),m(alpha,c),m(t,v),m(s,w)
        stapleton = (m(a^bp,u^m(alpha,vp)),m(m(alpha,a)^bp,u^vp),
                     m(m(alpha,bp)^cp,vp^wp),m(bp^cp,vp^m(alpha,wp)),
                     m(bp,u^m(alpha^1,vp)^m(alpha,wp)))
        assert stapleton == (P,m(alpha,P1),Q,m(alpha,Q1),m(l,T))
    print("F4: 4096 input pairs, four outputs and both five-product correspondences PASS.")


def mul(x,y):
    # The bits of an integer are the coefficients in F2[epsilon].
    out = 0
    while y:
        if y & 1:
            out ^= x
        x <<= 1
        y >>= 1
    return out


def check_degeneration():
    eps = 2
    t = 1 ^ eps
    for a,b,c,u,v,w in product(range(2),repeat=6):
        def interpolate(f,g):
            f1 = mul(f^b,g^v)
            ft = mul(f^mul(t,b),g^mul(t,v))
            return mul(t,f1)^ft, f1^ft
        ip,jp = interpolate(a,u)
        iq,jq = interpolate(c,w)
        last = mul(eps,mul(b,u^w^mul(eps,v)))
        result = ip,jp^last,jq^last,iq
        block = a*u^b*v,a*v^b*w,b*u^c*v,b*v^c*w
        correct = tuple((z<<1) ^ ((b*v)<<2 if i in (0,3) else 0)
                        for i,z in enumerate(block))
        assert result == correct
    print("F2[epsilon] polynomial identity: all 64 binary input pairs, all four outputs")


if __name__ == "__main__":
    check_degeneration()
    check_f4()
