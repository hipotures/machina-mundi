"""Verify upper bounds using witnesses only, ignoring t4f2_ranks.npy.
Input coverage up to invertible maps and permutations is assumed separately.
"""
import csv
from collections import Counter
import hashlib
from itertools import product, combinations_with_replacement
from pathlib import Path
import runpy

root=Path(__file__).resolve().parent
sc=runpy.run_path(str(root/'binary.py'))
require=sc['require']
N=394776
small={(2,3,4):5,(2,4,4):6,(3,3,4):6,(3,4,4):8}
masks=[sum(1<<j for j in range(64) if (j//step)%4==0) for step in (16,4,1)]


def load(part,size):
    data=(root/f't4f2_{part}.npy').read_bytes()
    require(len(data)==80+size*N and data[:8]==b'\x93NUMPY\x01\x00',part)
    print(part,hashlib.sha256(data).hexdigest())
    return data[80:]


def dims(t):
    return tuple(sorted(sc['rank']([(t>>(i*step))&mask for i in range(4)])
                        for step,mask in zip((16,4,1),masks)))


def scan():
    data=load('tensors',8)
    terms=load('decompositions',27)
    require(max(terms)<16,'non-nibble factor')
    lut=[0]*4096
    for a,b,c in product(range(1,16),repeat=3):
        lut[a+16*b+256*c]=sc['decode'](bytes([a,b,c]))
    stats=Counter()
    maxima=Counter()
    full=0
    reduced=0
    long={}
    for i in range(N):
        t=int.from_bytes(data[i*8:i*8+8],'little')
        acc=n=0
        for j in range(i*27,i*27+27,3):
            piece=lut[terms[j]+16*terms[j+1]+256*terms[j+2]]
            acc ^= piece
            n+=bool(piece)
        require(t and t==acc,i)
        stats[n]+=1
        shape=dims(t)
        if shape[0]<4:
            require(t>>48==0,("missing zero fourth slice",i))
            reduced+=1
        if n>5:
            if shape==(4,4,4):
                full+=1
                if n==9:
                    long[i]=(t,terms[27*i:27*i+27])
            else:
                for size in small:
                    if all(a<=b for a,b in zip(shape,size)):
                        maxima[size]=max(maxima[size],n)
    require(stats[1]==1 and reduced==3143,'base and smaller representatives')
    print('rows with smallest dimension < 4 and fourth slice zero',reduced)
    print('verified upper formulas',sum(stats.values()),sorted(stats.items()))
    print('full format with witness length > 5',full)
    require(all(maxima[size]<=small[size] for size in small),'small bounds')
    print('upper bounds in smaller formats',[(size,max(5,maxima[size])) for size in small])
    with (root/'rank9.csv').open() as f:
        seen={}
        for rec in csv.DictReader(f):
            i=int(rec['row_zero_based'])
            require(i not in seen,i)
            seen[i]=(int(rec['tensor_hex'],16),bytes.fromhex(rec['witness_hex']))
    require(long==seen and len(seen)==stats[9]==556,'nine-term list differs')
    print('rows requiring the support test',len(long))


def upper(a,b,c):
    a,b,c=sorted([a,b,c])
    # A subspace of dimension <=5 in M_3 is in a hyperplane
    # spanned by eight rank-one matrices.
    bounds={**small,(3,3,5):8}
    return min([a*b]+[r for (i,j,k),r in bounds.items() if a<=i and b<=j and c<=k])


def formats():
    for s in (7,8,9):
        left=[]
        for a,b,c in combinations_with_replacement(range(3,s+1),3):
            if upper(a,b,c)<s:continue
            for p,e,f in product(range(s),range(b+1),range(c+1)):
                if p+e+f<s<=p+upper(a,e,f) and p+e>=b and p+f>=c:
                    left.append((a,b,c,p,e,f))
        print('s',s,'surviving (a,b,c,p,e,f)',left)
        expected=[] if s<9 else [(4,4,4,0,4,4),(4,4,4,1,3,4),(4,4,4,1,4,3),
            (4,4,5,1,3,4),(5,5,5,2,3,3),(5,5,5,3,2,3),(5,5,5,3,3,2),(5,5,6,3,2,3)]
        require(left==expected,s)


if __name__=='__main__':
    formats()
    scan()
