"""Count binary 4 x 4 x 4 tensor orbits by Burnside's lemma.

Python 3.10+, standard library only. No tensor catalogue is used.
The acting group is GL(4,2)^3 semidirect S_3. Point counts include zero.
"""
from itertools import product


I = (1, 2, 4, 8)   # matrices are tuples of columns, each a four-bit vector


def require(test, message):
    if not test:
        raise ValueError(message)


def conjugacy_classes():
    group = {}
    for columns in product(range(1, 16), repeat=4):
        image = [0]
        for col in columns:
            if col in image:   # in the span of the preceding columns
                break
            image += [x ^ col for x in image]
        else:
            group[columns] = image
    require(len(group) == 15 * 14 * 12 * 8, 'group order')
    # h is the table of all 16 images, inv contains the columns of h^-1.
    changes = [(h, tuple(h.index(e) for e in I)) for h in group.values()]
    unseen = set(group)
    classes = []
    for a, table in group.items():
        if a not in unseen:
            continue
        orbit = {tuple(h[table[x]] for x in inv) for h, inv in changes}
        require(a in orbit and orbit <= unseen, 'invalid conjugacy class')
        unseen -= orbit
        classes.append((a, len(orbit)))
    require(not unseen, 'incomplete class partition')
    return classes


indices = list(product(range(4), repeat=3))


def pure(a, b, c):
    return sum(1 << (16*i + 4*j + k) for i, j, k in indices
               if (a >> i) & (b >> j) & (c >> k) & 1)


products = {(a, b, c): pure(a, b, c) for a, b, c in product(range(1, 16), repeat=3)}


def fixed(a, b, c, perm):
    """Apply the axis permutation first, then the three matrices."""
    i, j, k = perm
    pivots = [0] * 64
    nullity = 64
    for n, t in enumerate(indices):
        # Column n of g - I, indexed by the basis tensor e_i x e_j x e_k.
        col = products[a[t[i]], b[t[j]], c[t[k]]] ^ (1 << n)
        while col:
            p = col.bit_length() - 1
            if pivots[p]:
                col ^= pivots[p]
            else:
                pivots[p] = col
                nullity -= 1
                break
    return 1 << nullity


def main():
    classes = conjugacy_classes()
    m = sum(size for _, size in classes)
    print('GL(4,2) order', m, 'classes', len(classes))
    print('class sizes', sorted(size for _, size in classes))
    require(fixed(I, I, I, (0, 1, 2)) == 1 << 64, 'identity action')
    require(fixed(I, I, I, (1, 0, 2)) == 1 << 40, 'plain swap')
    require(fixed(I, I, I, (2, 0, 1)) == 1 << 24, 'plain 3-cycle')

    # Conjugate the labels around each cycle to one product and identities.
    # A cycle of length d admits m**(d-1) choices for each given product.
    identity = sum(u*v*w * fixed(a, b, c, (0, 1, 2))
                   for (a, u), (b, v), (c, w) in product(classes, repeat=3))
    swap = m * sum(u*v * fixed(a, I, b, (1, 0, 2))
                   for (a, u), (b, v) in product(classes, repeat=2))
    cycle = m**2 * sum(u * fixed(a, I, I, (2, 0, 1)) for a, u in classes)
    for name, count in [('identity', identity), ('transposition', swap), ('3-cycle', cycle)]:
        require(count % m**3 == 0, 'nonintegral coset average')
        print(name, 'fixed-point sum per permutation', count, 'average', count // m**3)

    total = identity + 3*swap + 2*cycle
    order = 6*m**3
    require(total % order == 0, 'nonintegral Burnside count')
    print('fixed-point sum', total, 'group order', order)
    print('all orbits', total // order)
    print('nonzero orbits', total // order - 1)


if __name__ == '__main__':
    main()
