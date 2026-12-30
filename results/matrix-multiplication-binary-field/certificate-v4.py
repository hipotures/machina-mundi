"""Finite part of paper.tex. Standard Python 3.10+, no floating point."""
from collections import Counter
from math import isqrt
from fractions import Fraction

D = 10**9
K = 556*D//1000                 # epsilon <= 0.112
V = (D-K)//2                    # t >= v >= V
START = (V, 44*D//100, V, D, V, 74*D//100)


def up(a, b):
    assert b > 0
    return -(-a//b)


def root(a, b, c):
    """Upper bound for the larger root in scaled coordinates, or -1."""
    assert a > 0
    disc = b*b-4*a*c
    return -1 if disc < 0 else (-b+isqrt(disc))//(2*a)+1


def strip(t, i, j, s):
    """Lower and upper bounds on xi, with t low and i, j, s high."""
    assert i >= t > 0
    gap = (t*D//i+i if i*i <= t*D else isqrt(4*t*D))-j-s
    rate = i*(t+i)-t*D
    lo, hi = 0, i
    if gap > 0:
        lo = t*D//i
        if rate > 0:
            lo = min(lo, gap*t*D//rate)
    if rate < 0:                # i^2 < t, so xi <= i rules out xi >= t/i
        hi = min(hi, up(-gap*t*D, -rate))
    return lo, hi


def coupled(y, other, G, Gother, L, u):
    """Does the necessary test for Y allow these bounds? L bounds k+t."""
    if y == 0:
        return True
    support = min(D, root(1, -L-G, D*y))
    if support < 0:
        return False
    w_other = min(D-u, Gother+up((L+Gother)**2, 4*D))
    denominator = max(L-other, w_other)
    assert denominator > 0
    slack = L-y-y*D//(G+y)
    return (D-support)*other <= slack*denominator


def reject(box, low, H):
    """A reason excluding this closed h interval. None requests subdivision."""
    t, T, p, P, r, R = box
    lam, u = D-p, D-K-T
    assert u > 0
    R = min(R, K+H-t)
    if R < r or P*R < t*D or K+H < 2*u:
        return 'first support'
    M, Md = K+H-u, K+H-t        # different upper bounds on A*-u and A*-t
    assert M > 0 and Md > 0
    J = max(0, r+D-2*K-H)
    if J > M:
        return 'removed terms'
    G = K-t-r+up(lam*(M-J), M)
    if G < 0:
        return 'projection'
    L = K+T
    W = root(1, D-G-L, -G*D)
    Y = min(up(L*W, D+W), up((L+G)**2, 4*D))
    amin = max(t, D-W, D-G-Y)
    S, B = up(P+R, 2), P+R-amin
    if B < t or S*S < t*D:
        return 'other support'
    X, Xhi = strip(t, R, B, S)
    Z, Zhi = strip(t, B, R, S)
    if X > Xhi or Z > Zhi or X+Z > S:
        return 'strips'
    amax = min(D, S+isqrt(S*S-t*D)+1)
    if R*R < t*D:
        rate = max(0, (R+t)*R-t*D)
        amax = min(amax, 3*S-t*D//R-R+up(rate*min(R,S-Z), t*D))
    if amax < amin or X > P or Z > amax:
        return 'support range'
    if amax*Xhi+P*Zhi < t*D:
        return 'upper widths'
    def capacity(x):
        return amax*x+(P-x)*(S-x)
    if max(capacity(X), capacity(S-Z)) < t*D:
        return 'capacity'

    # The fresh projection uses the original list on I.
    if R*(t+R) <= t*D and M <= 4*t:
        top = K+Y+S
        if ((top+D-t)**2*M*M < 4*t*(M+D)*(2*M-t)*D
                and top < 2*(t*D//R)+M-up(M*t*D, R*(t+R))):
            return 'fresh projection'

    # Opposite orientation. nu is a lower bound, nu_hi an upper bound.
    den = lam+2*T+K-D-low
    if low > 0 and den <= 0:
        return 'dual support'
    nu = low*D//den if low > 0 else 0
    nu_hi = D-u*D//M
    if nu > nu_hi or nu >= D:
        return 'dual support'
    rd = u*D//(D-nu)
    Jd = max(0, rd+D-2*K-H)
    if Jd > Md:
        return 'dual removed terms'
    Gd = K-u-rd+up(nu_hi*(Md-Jd), Md)
    c = nu*D//Md
    yd = max(0, u-K+c*(nu-2*K-H)//D+isqrt(4*c*(D+c)*u//D))
    y = max(0, D-amax-G)
    if Gd < 0 or y > Y or 4*D*yd > (L+Gd)**2:
        return 'dual projection'
    if not coupled(y, yd, G, Gd, L, u):
        return 'coupling'
    if not coupled(yd, y, Gd, G, L, u):
        return 'dual coupling'
    return None


def cover():
    todo = [START]
    stats = Counter()
    outer = inner = 0
    while todo:
        box = todo.pop()
        outer += 1
        t, T, p, P, r, R = box
        lam, u = D-p, D-K-T
        low = max(0, t+r-K, t+t*D//P-K)
        H = root(D+lam, (D+lam)*(K-u)-lam*D, lam*D*(2*u-K))
        if H < low or K+H < 2*u:
            stats['first h'] += 1
            continue
        M1 = K+H
        if (D-P)*M1 >= (M1-2*u)*(2*M1-3*u):
            H = min(H, root(2, 2*K-3*u-lam, lam*(2*u-K)))
        if H < low:
            stats['second h'] += 1
            continue

        # On an inconclusive trial, discard its partial counts and split
        # the outer box. In that case each child restarts the full h check.
        pending, exclusions = [(low, H)], []
        while pending:
            lo, hi = pending.pop()
            inner += 1
            why = reject(box, lo, hi)
            if why is not None:
                exclusions.append(why)
                continue
            if hi-lo <= 2*(T-t)+P-p+R-r+1:
                break
            mid = (lo+hi)//2
            pending.extend([(lo, mid), (mid, hi)])
        else:
            stats.update(exclusions)
            continue
        widths = (T-t, P-p, R-r)
        if max(widths) <= 1:
            raise RuntimeError(('unresolved', box, lo, hi))
        j = 2*max(range(3), key=lambda k:
                  (3, 1, 1)[k]*widths[k] if widths[k] > 1 else 0)
        mid = (box[j]+box[j+1])//2
        assert box[j] < mid < box[j+1]
        todo.append(box[:j]+(mid,)+box[j+1:])
        todo.append(box[:j+1]+(mid,)+box[j+2:])
    print('Outer nodes', outer, 'Inner trials', inner)
    print('Exclusions', sum(stats.values()), dict(sorted(stats.items())))
    print('All boxes excluded through epsilon =', 2*K-D, '/', D)


def symmetric_branch():
    def test(e):
        t, r = (1-e)/4, (1+3*e)/4
        return (1+r)*(1+r+r*r/t)*r-4*t
    left = Fraction(125936268962631, 10**15)
    right = left+Fraction(1, 10**15)
    assert test(left) < 0 < test(right)
    print("Symmetric branch only: 0.125936268962631 < epsilon_0 < 0.125936268962632")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    cover()
    symmetric_branch()
