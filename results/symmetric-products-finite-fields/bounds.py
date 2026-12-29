"""Exact lower bounds for the full product of two symmetric matrices.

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
