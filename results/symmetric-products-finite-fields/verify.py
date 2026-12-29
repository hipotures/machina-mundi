"""Reproduce the numerical statements in the integrated SSn paper.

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
