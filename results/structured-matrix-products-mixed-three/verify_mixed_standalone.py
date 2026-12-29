#!/usr/bin/env python3
"""Check the mixed-product finite lemmas with the Python standard library.

The construction uses only the input spaces, integer elementary operations,
and explicit minors of order at most three. It reads no certificates or files.
"""
from collections import Counter, defaultdict
from itertools import combinations as choose, combinations_with_replacement as multisets
from itertools import permutations, product
from math import gcd

if not __debug__:
    raise RuntimeError("Run this checker with assertions enabled.")

pairs = list(multisets(range(3), 2))
six = range(6)
dims = range(3)


def unit(x):
    a = abs(x)
    return a != 0 and a & (a - 1) == 0


def entry(k, i, j, sign):
    u,v = pairs[k]
    return int((i,j)==(u,v)) + sign*int(u!=v and (i,j)==(v,u))


def tensor(a,b,i,j):
    return sum(entry(a,i,k,1)*entry(b,k,j,-1) for k in dims)


def planes():
    # Matrix of the three omitted coordinates of pi, for every symmetric input.
    def coeff(a,r,b,c):
        i,j = pairs[r]
        return sum(entry(b,k,i,-1)*tensor(a,c,k,j)
                   +entry(c,k,i,-1)*tensor(a,b,k,j) for k in dims)
    ranks = Counter()
    for omitted in choose(six,3):
        M = [[coeff(a,r,b,c) for b,c in multisets(six,2)]
             for a,r in product(six,omitted)]
        piv,_ = quotient(M)
        ranks[len(piv)] += 1
    assert ranks=={15:14,16:6}
    print('Coordinate obstruction, all 20 three-planes:',dict(ranks))


def quotient(rows):
    # Return independent relations and a projection to the remaining coordinates.
    # A row step replaces row x by p*x-x[c]*pivot. The multiplier p is a unit
    # away from 2. Hence every step works simultaneously in all odd fields.
    rows = [list(r) for r in rows]
    n = len(rows[0])
    piv = []
    for c in range(n):
        k = len(piv)
        opts = [(abs(rows[i][c]),i) for i in range(k,len(rows)) if unit(rows[i][c])]
        if not opts:
            continue
        _,i = min(opts)
        rows[k],rows[i] = rows[i],rows[k]
        p = rows[k][c]
        for j,x in enumerate(rows):
            if j!=k and x[c]:
                rows[j] = [p*t-x[c]*s for t,s in zip(x,rows[k])]
                h = gcd(*rows[j])
                if h:
                    rows[j] = [t//(h & -h) for t in rows[j]]
        piv.append(c)
    assert not any(map(any,rows[len(piv):]))
    for i,c in enumerate(piv):
        assert unit(rows[i][c]) and all(not rows[i][d] for d in piv if c!=d)
    free = sorted(set(range(n))-set(piv))
    # Clear all denominators by one multiplier common to the whole projection.
    den = max(abs(rows[i][c]) for i,c in enumerate(piv))
    def project(x):
        return [den*x[j]-sum(x[c]*(den//rows[i][c])*rows[i][j]
                             for i,c in enumerate(piv) if x[c]) for j in free]
    return piv,project


def weight(*signs):
    return tuple(sum(s*pairs[x].count(i) for s,x in signs) for i in dims)


def system():
    P = [[tensor(a,b,i,j) for a,b in product(six,repeat=2)]
         for i,j in product(dims,repeat=2)]
    piv,_ = quotient(P)
    assert len(piv)==9
    E = defaultdict(list)
    for a,b in product(six,repeat=2):
        if 6*a+b not in piv:
            E[weight((-1,a),(1,b))].append((a,b))
    assert Counter(map(len,E.values()))=={1:12,2:6,3:1}

    rows = [(a,i,j) for a in six for i,j in choose(six,2)]
    def wedge(x,k):
        return [x[6*a+i]*(j==k)-x[6*a+j]*(i==k) for a,i,j in rows]
    rel = [wedge(x,k) for x,k in product(P,six)]
    piv,project = quotient(rel)
    assert len(piv)==48 and all(not any(project(x)) for x in rel)
    Q = defaultdict(list)
    for i,(a,b,c) in enumerate(r for j,r in enumerate(rows) if j not in piv):
        Q[weight((-1,a),(1,b),(1,c))].append(i)
    assert Counter(map(len,Q.values()))=={1:15,2:9,3:3}
    cols = {}
    for w in E:
        for k in six:
            z = tuple(t+pairs[k].count(i) for i,t in enumerate(w))
            cols[w,k] = (z,[])
            for a,b in E[w]:
                x = [int(i==6*a+b) for i in range(36)]
                vec = project(wedge(x,k))
                assert all(not c or i in Q.get(z,()) for i,c in enumerate(vec))
                cols[w,k][1].append(tuple(vec[i] for i in Q.get(z,())))
    print('P rank 9, exterior relations rank 48, all 162 projected columns rebuilt.')
    return E,cols


def cells(n,k):
    # Encode an entry by 0,1 for constants, or 2+i for a new variable.
    if n==k:
        yield 0,tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
        return
    assert k==1 or (n,k)==(3,2)
    for pivot in range(n):
        tail = n-1-pivot
        line = (0,)*pivot+(1,)+tuple(range(2,2+tail))
        if k==1:
            yield tail,(line,)
        else:
            # Kernel of the covector obtained by negating the free coordinates.
            yield tail,tuple(tuple(line[i] if j==pivot else int(i==j)
                                   for j in range(n)) for i in range(n) if i!=pivot)


def blocks(spec,cell,cols):
    # Affine forms as integer vectors beginning with the constant coefficient.
    n = 1+sum(d for d,_ in cell)
    off = 0
    M = defaultdict(list)
    for w,(d,lines) in zip(spec,cell):
        for k in six:
            z,images = cols[w,k]
            if not images[0]:
                continue
            for line in lines:
                column = []
                for row in zip(*images):
                    f = [0]*n
                    for coeff,l in zip(row,line):
                        if l:
                            f[0 if l==1 else off+l-1] += coeff
                    column.append(tuple(f))
                M[z].append(column)
        off+=d
    return list(M.values())


# A polynomial is a tuple of pairs (sorted monomial, integer coefficient).
# The empty monomial is the constant and () is the zero polynomial.
def normalize(d):
    g = gcd(*d.values())
    if not g:
        return ()
    terms = sorted((m,c) for m,c in d.items() if c)
    h = (g & -g)*(1 if terms[0][1]>0 else -1)
    return tuple((m,c//h) for m,c in terms)


def minor(M,cs,rs):
    terms = defaultdict(int)
    for perm in permutations(rs):
        inv = sum(i>j for i,j in choose(perm,2))
        accum = {(): (-1)**inv}
        for c,r in zip(cs,perm):
            nxt = defaultdict(int)
            for i,v in enumerate(M[c][r]):
                if v:
                    for m,t in accum.items():
                        key = tuple(sorted(m+(i,))) if i else m
                        nxt[key] += v*t
            accum = nxt
        for m,t in accum.items():
            terms[m] += t
    return normalize(terms)


def minors(M):
    assert 1<=len(M)<=4 and 1<=len(M[0])<=3
    return [set(minor(M,cs,rs) for cs in choose(range(len(M)),k)
                for rs in choose(range(len(M[0])),k))-{()}
            for k in range(1,1+min(len(M),len(M[0]))) ]


ONE = (((),1),)


def affine(p):
    return all(len(m)<=1 for m,c in p) and any(m and unit(c) for m,c in p)


def verify(mats,known,stats,depth=0,table=None):
    # At every node, including after substitutions, check the constant guards.
    assert ONE in known and () not in known
    assert all(g == ONE or any(m for m, _ in g) for g in known)
    stats['nodes']+=1
    stats['depth'] = max(stats['depth'],depth)
    if table is None:
        table = [minors(M) for M in mats]
    lower = 0
    freq = Counter()
    for levels in table:
        best = max([0]+[k for k,L in enumerate(levels,1) if L & known])
        lower += best
        if lower>=14:
            stats['leaves']+=1
            return
        for k,L in enumerate(levels[best:],best+1):
            freq.update({p:k-best for p in L if affine(p)})
    if not freq:
        raise ValueError(f'Unresolved cell, rank lower bound {lower}')
    f = min(freq,key=lambda p:(-freq[p],len(p),p))
    assert f not in known
    assert all(abs(c) == 1 for _, c in f)
    stats['splits']+=1
    verify(mats,known|{f},stats,depth+1,table)   # f != 0

    # f == 0. Substitute one variable in all affine forms. Scale the entire
    # matrix by the same nonzero scalar, hence preserve every block rank.
    i,a = next((m[0],c) for m,c in f if m and unit(c))
    n = len(mats[0][0][0])
    def vec(p):
        d = dict(p)
        return tuple(d.get((j,) if j else (),0) for j in range(n))
    F = vec(f)
    def replace(x):
        return tuple(a*b-x[i]*c for b,c in zip(x,F))
    guards = {normalize({(j,) if j else ():v for j,v in enumerate(replace(vec(p)))})
              for p in known}
    if () in guards:
        stats['empty']+=1
        return
    assert ONE in guards
    verify([[[replace(x) for x in col] for col in M] for M in mats],
           guards,stats,depth+1)


def main():
    planes()
    E,cols = system()
    # Enumerate four weight labels with multiplicity. A coordinate permutation
    # preserves the mixed tensor and may only change signs on skew generators.
    reps = set()
    count = 0
    for tup in multisets(sorted(E),4):
        spec = Counter(tup)
        if any(k>len(E[w]) for w,k in spec.items()):
            continue
        count+=1
        reps.add(min(tuple(sorted(tuple(w[i] for i in p) for w in tup))
                     for p in permutations(dims)))
    assert (count,len(reps))==(4986,866)
    stats = Counter()
    for tup in sorted(reps):
        spec = Counter(tup)
        factors = [cells(len(E[w]),k) for w,k in spec.items()]
        for cell in product(*factors):
            verify(blocks(spec,cell,cols),{ONE},stats)
            stats['cells']+=1
    assert stats==Counter(cells=3093,nodes=3907,leaves=3500,splits=407,depth=6)
    assert stats['nodes']==stats['cells']+2*stats['splits']-stats['empty']
    print('4986 assignments, 866 orbits. Independent minor check:',dict(stats))
    print('All nonzero split coefficients are +1 or -1. The only constant guard is 1.')
    print('PASS. Each consistent leaf certifies rank >= 14 away from characteristic 2.')


if __name__ == '__main__':
    main()
