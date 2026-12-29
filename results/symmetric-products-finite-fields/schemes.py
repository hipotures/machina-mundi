"""Verify formulas for the full product of two symmetric matrices.

Run python3 -IB schemes.py. An optional directory argument checks the nine
source files in an existing Machina Visualis data/live-catalog/schemes tree.

Both inputs use the upper triangle in row order, including the diagonal.
Outputs use row order on all n^2 entries. Sparse positions, retained rows
and source term indices start at zero. Signed circuit wires start at one.
"""

import argparse
import json
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from math import gcd, lcm
from pathlib import Path


DATA = Path(__file__).resolve().parent / "data"

# Each (order, length) specifies the total additions, nontrivial scalings
# and common denominator of the expanded circuit terms.
CIRCUITS = {
    (2, 5): (14, 1, 2),
    (3, 14): (53, 3, 2),
    (3, 15): (48, 0, 1),
    (5, 56): (259, 9, 4),
    (5, 63): (260, 0, 1),
}
# Common denominators of the projected terms.
PROJECTIONS = {
    (4, 32): 4, (4, 33): 1, (6, 101): 1, (7, 151): 3, (7, 152): 1,
    (8, 220): 3, (8, 231): 1, (9, 319): 1, (10, 428): 1,
}


def pair(i, j):
    return (i, j) if i <= j else (j, i)


def sparse_term(u, v, w):
    """Write u tensor v tensor w as [denominator, U, V, W] over the integers."""
    denominator = 1
    vectors = []
    for row in (u, v, w):
        scale = lcm(*(x.denominator for x in row))
        denominator *= scale
        vectors.append([[i, int(scale * x)] for i, x in enumerate(row) if x])
    for row in vectors:
        factor = gcd(denominator, *(x for i, x in row))
        denominator //= factor
        for item in row:
            item[1] //= factor
    return [denominator, *vectors]


def linear_map(table, inputs, outputs, denominator):
    """Expand each gate as a linear combination of the original inputs."""
    assert table["inputs"] == inputs and len(table["outputs"]) == outputs
    wires = [[int(i == j) for j in range(inputs)] for i in range(inputs)]

    def read(index):
        assert type(index) is int and 1 <= abs(index) <= len(wires)
        row = wires[abs(index) - 1]
        return row if index > 0 else [-x for x in row]

    for op, i, j in table["gates"]:
        if op == "A":
            row = [x + y for x, y in zip(read(i), read(j))]
        else:
            assert op == "S" and type(j) in (str, int)
            scalar = Fraction(j)
            assert abs(scalar) not in (0, 1) and denominator % scalar.denominator == 0
            row = [scalar * x for x in read(i)]
        wires.append(row)
    return [read(i) for i in table["outputs"]]


def circuit_terms(n, length):
    path = DATA / f"ss{n}-{length}.json"
    record = json.loads(path.read_bytes())
    assert record["original"] == path.name and (record["n"], record["M"]) == (n, length)
    additions, scalings, denominator = CIRCUITS[n, length]
    counts = Counter(op for axis in "UVW" for op, i, j in record[axis]["gates"])
    assert counts == Counter(A=additions, S=scalings)
    assert (record["A"], record["S"]) == (additions, scalings)
    d = n * (n + 1) // 2
    u = linear_map(record["U"], d, length, denominator)
    v = linear_map(record["V"], d, length, denominator)
    w = linear_map(record["W"], length, n * n, denominator)
    # Product k contributes through column k of the output map.
    return [sparse_term(*term) for term in zip(u, v, zip(*w), strict=True)]


def check_tensor(n, length, terms, scale):
    """Expand all terms, then subtract the schoolbook product coefficientwise."""
    d = n * (n + 1) // 2
    assert len(terms) == length
    assert lcm(*(term[0] for term in terms)) == scale
    delta = [0] * (d * d * n * n)
    for denominator, u, v, w in terms:
        assert type(denominator) is int and denominator > 0
        for vector, size in ((u, d), (v, d), (w, n * n)):
            assert vector and len({i for i, x in vector}) == len(vector)
            assert all(type(i) is int and 0 <= i < size and type(x) is int and x
                       for i, x in vector)
            # Each factor stays nonzero after every admissible prime reduction.
            assert gcd(*(x for i, x in vector)) == 1
        for a, x in u:
            for b, y in v:
                offset = (a * d + b) * n * n
                weight = x * y * (scale // denominator)
                for c, z in w:
                    delta[offset + c] += weight * z

    slots = {p: k for k, p in enumerate(combinations_with_replacement(range(n), 2))}
    for i, j, k in product(range(n), repeat=3):
        a, b = slots[pair(i, k)], slots[pair(k, j)]
        delta[(a * d + b) * n * n + i * n + j] -= scale
    assert not any(delta), (n, length, next(i for i, x in enumerate(delta) if x))
    return len(delta)


def check_source(directory, record):
    """Reconstruct a principal restriction from a hash-checked catalogue file."""
    name = record["original"]
    assert Path(name).name == name
    raw = (directory / name).read_bytes()
    assert sha256(raw).hexdigest() == record["sha256"], name
    lines = raw.decode("utf-8").splitlines()
    n = int(next(line.removeprefix("shape=ss") for line in lines if line.startswith("shape=ss")))
    rows = record["indices"]
    pairs = list(combinations_with_replacement(range(n), 2))
    inputs = [pairs.index(p) for p in combinations_with_replacement(rows, 2)]
    outputs = [i * n + j for i in rows for j in rows]
    projected, retained, fractional = [], [], []
    symbols = {"+": 1, "-": -1, "0": 0}
    terms = [line for line in lines if line[:1].isdigit()]
    assert len(terms) == record["source_length"]
    for k, line in enumerate(terms):
        position, text = line.split(":", 1)
        assert int(position) == k
        if "|" in text:
            u, v, w = ([Fraction(c) for c in part.split(",")] for part in text.split("|"))
        else:
            u, v, w = ([symbols[c] for c in part] for part in text.split())
        assert len(u) == len(v) == len(pairs) and len(w) == n * n
        if name == "ss7_r152_q.scheme.txt" and any(x.denominator > 1 for x in u + v + w):
            fractional.append(k)
            assert all(x % 3 == 0 for x in u) and all(x.denominator == 1 for x in v)
            assert all((3 * x).denominator == 1 for x in w)
        term = sparse_term([u[i] for i in inputs], [v[i] for i in inputs],
                           [w[i] for i in outputs])
        if all(term[1:]):
            retained.append(k)
            projected.append(term)
    assert retained == record["term_indices"] and projected == record["terms"], name
    if name == "ss7_r152_q.scheme.txt":
        assert fractional == [129, 141]


def check_formulas(directory=None):
    coefficients = 0
    for (n, length), (_, _, denominator) in CIRCUITS.items():
        coefficients += check_tensor(n, length, circuit_terms(n, length), denominator)
    records = json.loads((DATA / "projections.json").read_bytes())
    assert sorted((r["n"], r["length"]) for r in records) == sorted(PROJECTIONS)
    for record in records:
        n, length, terms = record["n"], record["length"], record["terms"]
        rows = [1, 2, 3, 4] if (n, length) == (4, 33) else list(range(n))
        assert record["indices"] == rows
        source_length = {(4, 32): 56, (4, 33): 63}.get((n, length), length)
        ids = record["term_indices"]
        assert record["source_length"] == source_length and len(ids) == length
        assert ids == sorted(set(ids)) and 0 <= ids[0] <= ids[-1] < source_length
        if (n, length) == (7, 152):
            assert max(abs(x) for t in terms for vector in t[1:] for i, x in vector) == 4
        coefficients += check_tensor(n, length, terms, PROJECTIONS[n, length])
        if directory is not None:
            check_source(directory, record)
    assert coefficients == 740255 and len(CIRCUITS) + len(records) == 14
    return coefficients


def check_graph(n, edges, chosen):
    """Expand the graph formula over Z while counting the actual operations."""
    h = [[(i, i)] for i in range(n)]
    additions = products = 0
    for i, j in chosen:
        h[i].append((i, j))
        h[j].append((i, j))
        additions += 2
    # An output is a signed sum of monomials indexed by two input positions.
    output = {}
    for i, k in product(range(n), repeat=2):
        output[i, k] = Counter((a, pair(i, k)) for a in h[i])
        products += 1
    for i, j in edges:
        a = (i, j)
        if a in chosen:
            for k in range(n):
                # Multiply one difference, then use opposite signs in the two rows.
                products += 1
                additions += 1
                for row, sign in ((i, 1), (j, -1)):
                    output[row, k][a, pair(j, k)] += sign
                    output[row, k][a, pair(i, k)] -= sign
                    additions += 1
        else:
            cache = set()
            for k in range(n):
                for row, other in ((i, j), (j, i)):
                    monomial = a, pair(other, k)
                    if monomial not in cache:
                        cache.add(monomial)
                        products += 1
                    output[row, k][monomial] += 1
                    additions += 1
    assert products == n**3 - len(edges) - (n - 1) * len(chosen)
    assert additions == n**2 * (n - 1) + (n + 2) * len(chosen)
    for i, k in output:
        expected = Counter((pair(i, j), pair(j, k)) for j in range(n))
        assert output[i, k] == expected, (n, chosen, i, k)


def check_family():
    total = 0
    for n in range(2, 11):
        edges = list(combinations(range(n), 2))
        for size in range(len(edges) + 1):
            # All graphs through order five, then one prefix of each size.
            samples = combinations(edges, size) if n <= 5 else [edges[:size]]
            for chosen in samples:
                check_graph(n, edges, set(chosen))
                total += 1
    assert total == 1248
    return total


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions by running Python without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogue", type=Path, nargs="?", help="local source directory")
    args = parser.parse_args()
    coefficients = check_formulas(args.catalogue)
    graphs = check_family()
    extra = " Verified 9 catalogue sources." if args.catalogue is not None else ""
    print(f"Verified 14 formulas ({coefficients} coefficients), 5 circuit costs "
          f"and {graphs} graph identities with costs.{extra}")


if __name__ == "__main__":
    main()
