"""Check the example in Section 8, including its eleven-term formula.

The numerical identity comes from Khoruzhii, Gelß and Pokutta,
doi:10.1145/3815436.3815455, as used in doi:10.5281/zenodo.25737575.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import runpy

sc = runpy.run_path(str(Path(__file__).with_name('binary.py')))
require = sc["require"]


def triangular():
    # Binary reduction of Khoruzhii--Gelss--Pokutta flip-cpd
    # st-333-rank11-rec-0-2-1-z.txt, packed order (00,01,02,11,12,22).
    masks = [(48,32,32),(4,4,63),(3,4,4),(30,16,24),(3,2,3),(4,48,4),
             (6,20,30),(16,48,48),(2,30,10),(1,3,1),(10,24,8)]
    labels = [(i,j) for i in range(3) for j in range(i,3)]
    def idx(i,j):
        return labels.index(tuple(sorted((i,j))))
    for a,b,c in product(range(6),repeat=3):
        i,j = labels[c]
        target = sum((idx(i,k),idx(j,k))==(a,b) for k in range(3))%2
        got = sum((x>>a)&(y>>b)&(z>>c)&1 for x,y,z in masks)%2
        require(target==got,("st3 upper",a,b,c))
    print("st3 11 products checked on 216 coefficients")
    triples = [(idx(i,k), idx(j,k), idx(i,j)) for i,j in labels for k in range(3)]
    histogram = Counter(sc["slices"](6, triples, 2))
    require(histogram == {3:18, 4:31, 5:14}, ("output slice ranks", histogram))
    print("st3 output slice ranks", sorted(histogram.items()))
    for axis in range(3):
        require(min(sc["slices"](6, triples, axis)) > 0, ("conciseness", axis))
    for r,p,e,f in product(range(1,12),range(11),range(7),range(7)):
        if p+e+f>=r or p+e*f<r or p+e<6 or p+f<6:
            continue
        k = 6-f
        require(k>0 and p*2**(k-1)<3*(2**k-1),("st3 class",r,p,e,f))
    print("st3 criterion for all ranks through 11 checked")


if __name__ == "__main__":
    triangular()
