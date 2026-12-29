# Tensor Rank Lower Bounds for Symmetric and Patterned Matrix Products

Andrzej Marszałek · 29 December 2026 · [Preprint v2 and PDF on Zenodo](https://doi.org/10.5281/zenodo.25739178) · [Machina Mundi](https://github.com/hipotures/machina-mundi)

Multiplying two symmetric matrices of order n ≥ 2 takes at least **n² + n(n+1)/2 − 2** bilinear multiplications over every field. The same bound holds for a second matrix that is skew-symmetric off the diagonal with free diagonal. At n = 4 this gives 24, compared with the lower bound 16 from the output dimension alone.

The paper also treats two independent patterns of nonzero entry ratios and an arbitrary nonzero rectangular right space. For an unrestricted n × m right matrix the bound is **(2n − 1)m + n − 2**. All bounds concern ordinary tensor rank.

The mathematical proofs are in the paper. The Python scripts are optional consistency checks.

## Changes since [version 1](https://doi.org/10.5281/zenodo.25737935)

Let b be the dimension of the right input space U, q the dimension spanned by all its rows and d the dimension spanned by the products AB. When **d < nq**, Theorem 1.5 gives the lower bound **2b − q + 3n − 3** for q ≥ 3. For q = 2 the right space is one-dimensional and the rank is exactly **2n − 1**. Lemma 4.1 strengthens the dimension estimate from d − b ≥ n − 1 to d − b ≥ 2n − 2 under the same hypothesis.

Section 5 gives an example of exact rank **11** over every field. The first two columns of the 3 × 3 right matrix are the first two coordinate vectors multiplied by a common scalar. Its third column is arbitrary. The lower bound is attained by five products for the first two columns and six for the last.

The comparison on page 3 cites the exact ranks for the [mixed product of order three](https://doi.org/10.5281/zenodo.25738820) and [one linear constraint at order two](https://doi.org/10.5281/zenodo.25737947).

## Verification

Run the following commands in this directory before rebuilding the PDF. The scripts use Python 3.10 or later with the standard library and assertions enabled.

```sh
set -e
sha256sum --check SHA256SUMS.txt
python3 -IB check_patterns.py
python3 -IB check_rectangular.py
```

`check_patterns.py` tests the local linear algebra for 4,096 pairs of order-four patterns over 𝔽₃ and 4,096 pairs of order-three patterns over 𝔽₅, along with smaller cases. `check_rectangular.py` checks the induction inequalities and dimension estimates on small binary spaces. It includes all 14,154 subspaces of binary 3 × 3 matrices with full row span and d < 9. It also checks all 216 integer coefficients of the eleven-product formula. Neither script needs a solver.

## Source and citation

The PDF is a separate download on Zenodo. The source ZIP contains the TeX, bibliography, verification material and a checksum list for the archive contents. To typeset the manuscript from `paper.tex` and `references.bib`, run `tectonic paper.tex`. The deposited PDF was built with Tectonic 0.17.0. A new build may have a different checksum.

Please cite Andrzej Marszałek, *Tensor Rank Lower Bounds for Symmetric and Patterned Matrix Products*, Zenodo, version 2 (2026), [10.5281/zenodo.25739178](https://doi.org/10.5281/zenodo.25739178).

The author's material is dedicated to the public domain under [CC0 1.0](LICENSE).
