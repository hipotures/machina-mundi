"""Elementary binary matrix and tensor operations for cover.py and support.py."""
from itertools import product

def require(test, note):
    if not test: raise ValueError(note)

def rank(xs):
    piv = {}
    for x in xs:
        while x:
            m = x.bit_length()
            if m in piv: x ^= piv[m]
            else:
                piv[m] = x
                break
    return len(piv)

def slices(n, triples, axis):
    # Contract in one mode with each nonzero binary linear functional.
    i, j, k = axis, (axis+1)%3, (axis+2)%3
    for v in range(1,1<<n):
        mat = [0]*n
        for t in triples:
            if (v >> t[i]) & 1: mat[t[j]] ^= 1<<t[k]
        yield rank(mat)

def words(v): return [i for i in range(4) if (v>>i)&1]

def unpack(t): return [i for i in product(range(4),repeat=3) if (t >> (16*i[0]+4*i[1]+i[2]))&1]

def decode(data):
    t = 0
    for i in range(0,len(data),3):
        vec = list(map(words,data[i:i+3]))
        require(all(vec),"zero factor")
        for a,b,c in product(*vec): t ^= 1<<(16*a+4*b+c)
    return t
