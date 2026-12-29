# Lower bounds for multiplying two symmetric matrices over finite fields

**Andrzej Marszałek** · Independent Researcher · [ORCID](https://orcid.org/0009-0006-6148-2965)

[Preprint v1, 29 December 2026](https://zenodo.org/records/25769996) ·
[DOI 10.5281/zenodo.25769996](https://doi.org/10.5281/zenodo.25769996) ·
[PDF](https://zenodo.org/records/25769996/files/symmetric-products-finite-fields.pdf) ·
[LaTeX](paper.tex) · [Standalone check](SSn-checks-v1.py)

The two symmetric inputs vary independently and every entry of their
product is required. The paper counts products of linear forms, with
linear operations free. The first three arguments are independent of
the external geometric border rank estimate used in Section 8.

## Reading the results

* Theorem 1.1 combines the sparse output argument in Section 2 with the
  sampling bounds in Sections 3 and 4. The binary leading coefficient is
  two. The error term matters at every finite order.
* Theorem 1.2 gives the lower bound n² + n(n+1)/2 over the binary field
  and the integers for n at least five. Sections 5 to 7 treat n at least
  six. Appendix A handles order five. Its binary rank remains in [40, 63].
* Section 8 proves a reduction for geometric border rank over the algebraic
  closure. Equation (24) also assumes the lower bound from reference [6].
  That assumption affects only the last column of Table 1 and comparisons
  involving that column. The checks do not certify the cited preprint.
* Section 9 gives sample sizes, the operation counts of a graph construction
  and small-order intervals. Appendix B retains the common-basis bound.
  For binary orders 24, 25 and 26 it exceeds the sampling bound.

## Verification

Run from the extracted directory with Python 3.10 or later. No downloads or
third-party Python packages are needed. Leave assertions enabled.

~~~sh
python3 -IB verify.py
python3 -IB bounds.py 5 24 25 26 32 100 1000 --q 2 3
python3 -IB bounds.py --exponent
~~~

The expected outputs of the first and third commands are in
[results.txt](results.txt) and [sample.txt](sample.txt). The check of
sample.txt explicitly enables the conditional column to test the arithmetic.
For a file integrity check on systems with GNU coreutils, run
<code>sha256sum -c SHA256SUMS.txt</code>.

| Column | Meaning |
|---|---|
| n, q | Order and finite field size. The latter must be a prime power. |
| lower | Maximum of the next four direct bounds, excluding the conditional column. |
| base | Exact results in orders 2 and 3, then the uniform bound or Theorem 1.2. |
| common, ell_B | Appendix B and the first maximizing sample length. |
| sample, k, ell | Theorem 4.1 optimized over its allowed sampling parameters. |
| krylov, k_chains, num_chains | Theorem 2.1 using one of the tested balanced partitions. |
| conditional | Equation (24), shown only with the --exponent flag. |

The calculator uses integer arithmetic and rational comparisons of radicals.
The Krylov search uses block counts ceil(n/t) for integer t from 2 through
min(n, 2 floor(cuberoot(n)) + 8), and k with q^(k-1) at most n. This is
a restricted search. Use the krylov function in bounds.py to try a specified
nonincreasing list of lengths. The crossover at 858 compares the sampling
and conditional columns alone.

## Scope of the checks

* [verify.py](verify.py) checks both numerical tables against the LaTeX,
  including the printed parameter choices. It brackets radicals by rational
  intervals, tests the compression identities, exercises the subspace and
  Krylov arguments in small dimensions and checks the constant terms of the
  three families through order 12. It runs both additional modules below.
* [finite.py](finite.py) checks the finite binary argument, including all
  234360 spanning vectors in the sixth power of the field of order eight
  for nine quadratic types, and the 32767 nonzero binary quadratics in
  five variables on all 155 projective lines.
* [schemes.py](schemes.py) compares 740255 coefficients for 14 formulas
  using exact arithmetic. It checks five circuit costs and 1248 graphs,
  using every labelled graph through order five and one prefix of the
  edge list for each size at orders six through ten.

These finite checks supplement the proofs. A verified formula supplies
an upper bound. An interval is exact only when the endpoints agree.

## Data and provenance

The five circuit files in data record the linear operations for both inputs
and the output. Their source digests refer to the original files before
translation of the field names into English. An A gate adds two signed wires. An S
gate scales a signed wire by an exact rational constant. Inputs come first
and wires start at one. U and V feed the componentwise products for W.

The nine projected formulas in [data/projections.json](data/projections.json)
were derived from the Machina Visualis structured multiplication catalogue
at revision 6958152ae06396f05a5ec508049b1a61d9ff7a34. Each record lists
the source name and digest, retained indices and terms. A term [d,U,V,W]
represents the outer product divided by d, using sparse [position,value]
pairs. Positions, retained indices and term numbers start at zero. Each
input uses row order in the upper triangle including the diagonal. The
output uses row order throughout. The coefficient check is self-contained.
To also check the source digests and repeat the projections, supply an
existing checkout as follows.

~~~sh
python3 -IB schemes.py /path/to/machina-visualis/data/live-catalog/schemes
~~~

The author dedicates the manuscript, programs and accompanying data
to the public domain under [CC0 1.0](LICENSE). The catalogue data also
use CC0. Source names and digests are retained for attribution.

## Standalone check and typesetting

The separate SSn-checks-v1.py includes readable source files and compressed
JSON data. It writes them to a private temporary directory and runs the same
checks there. The last two commands below expose the calculator and data.

~~~sh
python3 -IB SSn-checks-v1.py
python3 -IB SSn-checks-v1.py --bounds 100 --q 2 3
python3 -IB SSn-checks-v1.py --data > tables.json
~~~

For typesetting, run <code>tectonic paper.tex</code> with the required
TeX bundle available. The numerical checks do not require TeX.
To regenerate the standalone check, run
<code>python3 -IB make_standalone.py > rebuilt.py</code> and compare
rebuilt.py with SSn-checks-v1.py. The source ZIP omits the separately
deposited PDF. Its checksum manifest covers the supplied source files.
The repository manifest also covers the PDF.

## Citation

Andrzej Marszałek (2026). *Lower bounds for multiplying two symmetric
matrices over finite fields*. Version 1. Zenodo.
[10.5281/zenodo.25769996](https://doi.org/10.5281/zenodo.25769996).
