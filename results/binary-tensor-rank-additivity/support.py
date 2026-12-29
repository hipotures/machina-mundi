"""Necessary conditions for a fully mixed 17-term decomposition of two binary rank-nine tensors.

Python >=3.10, standard library. Run from the extracted directory.
Uses only the tensors and their nine-term witnesses in rank9.csv.
The proof of exhaustiveness of the input list is separate.
"""
import csv
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import runpy

root = Path(__file__).resolve().parent
sc = runpy.run_path(str(root/'binary.py'))
require = sc['require']
points = range(1,16)
lines = sorted({tuple(sorted((i,j,i^j))) for i,j in combinations(points,2)})
planes = [tuple(j for j in points if (i&j).bit_count()%2==0) for i in points]
require(len(lines)==35 and len(set(planes))==15,'subspace list')


@lru_cache(None)
def possible_weights(length):
    out=[]
    # Enumerate even some patterns not realized by a code.
    for ws in product([4,*range(6,length+1)],repeat=7):
        total=sum(ws)
        if total>4*length or total%4: continue
        w=(0,)+ws
        if any((w[i]+w[j]+w[i^j])%2 or abs(w[i]-w[j])>w[i^j] or
               w[i]+w[j]+w[i^j]>2*length for i,j in combinations(range(1,8),2)):
            continue
        out.append(w)
    return out


def short_subcode(length,cap,d,disjoint):
    count=0
    for w in possible_weights(length):
        if disjoint and any(w[i]==w[j]==4 and w[i^j]!=8
                            for i,j in combinations(range(1,8),2)):
            continue
        choices=[]
        for i in range(1,8):
            # Bit 1/2 if the first/second opposite list is constant.
            # Allow us to forget extra coincidences not forced by the inequality.
            slack=w[i]-d[i]
            if slack<2: break
            choices.append([3] if slack==2 else [1,2] if slack==3 else [0])
        else:
            for labels in product([0],*choices):
                if any(c and size>cap for c,size in zip(labels,w)):continue
                for i,j in combinations(range(1,8),2):
                    if labels[i]&labels[j] and w[i]+w[j]>w[i^j] and w[i]+w[j]+w[i^j]>2*cap:
                        break
                else:
                    count+=1
    return count


def basis_labels(a,b,c):
    return (0,a,b,a^b,c,a^c,b^c,a^b^c)


automorphisms = [basis_labels(a,b,c) for a,b,c in product(range(1,8),repeat=3)
                 if a!=b and c not in (a,b,a^b)]
require(len(set(automorphisms))==168,'order of GL(3,2)')


@lru_cache(None)
def canonical(d):
    return min(tuple(d[i] for i in perm) for perm in automorphisms)


def subspaces():
    for H in planes:
        a,b = H[:2]
        c = next(i for i in H if i not in (a,b,a^b))
        labels = basis_labels(a,b,c)
        require(tuple(sorted(labels[1:]))==H,'independent labels')
        yield labels


def image(triples,axis,x,offset):
    cols=[0]*4
    for t in triples:
        if (x >> t[axis])&1:
            cols[t[(axis-offset)%3]] ^= 1<<t[(axis+offset)%3]
    span={0}
    for v in cols:
        span |= {u^v for u in span}
    require(len(span)==4,'two-dimensional image')
    return frozenset(span)


def cost(w,q):
    k=4-q
    if k==0: return 0
    return ((1<<k)-1)*w-(17-w)*(1<<(k-1))


def minima():
    answer={}
    for d in (2,3,4):
        candidates=sorted((cost(w,q)+cost(w,r)+3*w,w,q,r)
                        for w in [4,*range(6,18)] for q,r in product(range(1,5),repeat=2)
                        if (w==4 or min(q,r)>=2) and d+q+r<=w)
        value=candidates[0][0]
        print('d',d,'minimum',value,'at',[c[1:] for c in candidates if c[0]==value])
        answer[d]=value
    require(answer=={2:-36,3:23,4:36},'cost bounds')
    return answer


def main():
    bounds=minima()
    spaces=list(subspaces())
    profiles=set()
    counts=Counter()
    sums=[]
    seen=set()
    excluded_by_C=[]
    with (root/'rank9.csv').open() as f:
        for record in csv.DictReader(f):
            row=int(record['row_zero_based'])
            t=int(record['tensor_hex'],16)
            d=bytes.fromhex(record['witness_hex'])
            require(len(d)==27 and sc['decode'](d)==t and row not in seen,'catalogue entry')
            seen.add(row)
            triples=sc['unpack'](t)
            data=[]
            total=0
            for axis in range(3):
                ranks=(0,*sc['slices'](4,triples,axis))
                require(min(ranks[1:])>=2 and max(ranks)<=4,('slice ranks',row,axis))
                require(''.join(map(str,ranks[1:]))==record['ranks_'+'abc'[axis]],row)
                h,j=ranks.count(2),ranks.count(3)
                counts[h,j]+=1
                require((h==0 and j<=9) or (h==1 and j<=6) or
                        (h,j) in ((2,1),(3,0)),('profile',row,axis,h,j))
                data.append((h,j))
                if h==3:
                    a,b,c=bad=[i for i in points if ranks[i]==2]
                    require(a^b==c,('not a line',row,axis))
                    require(any(len({image(triples,axis,x,off) for x in bad})==1
                                for off in (1,2)),('no common image',row,axis))
                for indices in spaces:
                    profile=canonical(tuple(ranks[i] for i in indices))
                    profiles.add((profile,h==3))
                value=sum(bounds[z] for z in ranks[1:])-3*136
                require(value==132-72*h-13*j,('cost',row,axis))
                total+=value
            for (h,j),(hh,jj) in combinations(data,2):
                if h==hh==1: require(min(j,jj)<=4,('neighbor profiles',row))
            if max(h for h,j in data)>=2:
                excluded_by_C.append(row)
            else:
                require(total>0,('nonpositive sum',row,total))
                sums.append(total)
    require(len(seen)==556,'input list')
    require(min(sums)==24,'three-axis minimum')
    print('rows',len(seen),'axes',sum(counts.values()),'contractions',sum(counts.values())*15)
    print('axis types',sorted(counts.items()))
    print('3-subspaces',sum(counts.values())*len(spaces),'distinct cases up to GL(3,2)',len(profiles))
    for length,cap in [(10,7),(11,6)]:
        counts_by_profile=[short_subcode(length,cap,d,disjoint) for d,disjoint in sorted(profiles)]
        print('length',length,'cap',cap,'possible weights',len(possible_weights(length)),
              'surviving marked patterns',sum(counts_by_profile))
        require(not any(counts_by_profile),'constant support bound')
    print('Section 5, rows with some h >= 2',len(excluded_by_C))
    print('Section 6, all h <= 1',len(sums),'minimum three-axis sum',min(sums))
    print('All profile conditions verified.')


if __name__=='__main__':
    main()
