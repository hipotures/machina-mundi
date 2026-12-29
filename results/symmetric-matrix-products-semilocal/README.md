# Symmetric Left Multiplication with One Linear Constraint over Semilocal Rings

Andrzej Marszałek · 29 December 2026 · [Preprint v2 and PDF on Zenodo](https://doi.org/10.5281/zenodo.25739725) · [Machina Mundi](https://github.com/hipotures/machina-mundi)

Let a symmetric 2 × 2 matrix multiply a 2 × m matrix subject to a single linear equation whose coefficients generate the unit ideal. Over a nonzero commutative semilocal ring the exact cost is **3m − 1** bilinear multiplications, except when the coefficient matrix has rank two over some two-element residue field. In that case the cost is **3m**.

For example, the constraint that the first two columns form a symmetric block saves no multiplication over 𝔽₂ and saves one over 𝔽₄, for every m ≥ 2. Over any field the geometric border rank is 3m − 1.

The paper proves both the lower bounds and the constructive upper bounds. The scripts provide optional checks of the local identities.

## Changes since [version 1](https://doi.org/10.5281/zenodo.25737947)

Theorem 1.3 extends the same exact classification to **local-global rings**, including arbitrary nonempty products of local rings, to **ℤ** and to **K[x]** for every field K. Section 2 gives one formula for all the saving cases. For instance, over ℤ the constraint B₂₁ = 4B₁₂ saves one product even though 1 − 4 is not a unit. Over 𝔽₂[x] the exceptional test amounts to checking the rank of the coefficient matrix at x = 0 and x = 1.

Proposition 3.2 treats any linear space of right inputs over a field. If the space has dimension d and its rows span q dimensions, its ordinary bilinear rank is at least **d + q**. For each feasible pair (d, q), a construction attains the bound. The paper also characterizes equality in the rounded Koszul bound for ordinary rank.

## Verification

Run the following commands in this directory before rebuilding the PDF. The scripts use Python 3.10 or later with the standard library and assertions enabled.

```sh
set -e
sha256sum --check SHA256SUMS.txt
python3 -IB check_hyperplanes.py
python3 -IB check_semilocal.py
python3 -IB check_identities.py
```

`check_hyperplanes.py` tests the inverse flattening and all seven binary lines, then checks the interpolation identities. `check_semilocal.py` verifies the polynomial identities for the two shared products after clearing denominators. It tests normalization on all 19,200 primitive two-by-two coefficient matrices over ℤ/12ℤ, the binary polynomial case through degree nine and a nonprincipal example over an eight-element local ring. `check_identities.py` verifies the first-order binary degeneration and the five-product formulas over 𝔽₄.

## Source and citation

The PDF is a separate download on Zenodo. The source ZIP contains the TeX, bibliography, verification material and a checksum list for the archive contents. To typeset the manuscript from `paper.tex` and `references.bib`, run `tectonic paper.tex`. The deposited PDF was built with Tectonic 0.17.0. A new build may have a different checksum.

Please cite Andrzej Marszałek, *Symmetric Left Multiplication with One Linear Constraint over Semilocal Rings*, Zenodo, version 2 (2026), [10.5281/zenodo.25739725](https://doi.org/10.5281/zenodo.25739725).

The author's material is dedicated to the public domain under [CC0 1.0](LICENSE).
