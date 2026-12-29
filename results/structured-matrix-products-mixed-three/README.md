# Tensor Rank and Border Rank of a Mixed Matrix Product of Order Three

Andrzej Marszałek · 29 December 2026 · [Preprint v2 and PDF on Zenodo](https://doi.org/10.5281/zenodo.25738820) · [Machina Mundi](https://github.com/hipotures/machina-mundi)

The left factor is symmetric. The right factor is skew-symmetric off the diagonal with free diagonal. Both factors are 3 × 3. The full ordered product has geometric border rank **14** over every field. Its ordinary rank is **14** over fields with at least three elements and **15** over 𝔽₂. The ranks over ℤ[1/2] and ℤ are 14 and 15, respectively.

The new lower bound outside characteristic two combines a written geometric argument with an exact finite verification. In characteristic two the input spaces coincide and the paper invokes [Reed’s symmetric result](https://doi.org/10.5281/zenodo.25469924). The integral and binary ranks also appear in the [earlier Machina Mundi paper](https://doi.org/10.5281/zenodo.25737575).

## Changes since [version 1](https://doi.org/10.5281/zenodo.25737939)

In characteristic different from two, Proposition 4.2 now applies to every 23-dimensional subspace of the kernel of multiplication. Corollary 4.3 gives an explicit family for which the space obtained by multiplying by the second set of linear forms has dimension exactly 110. None of these examples satisfies the full set of conditions for border rank at most 13, which would force dimension at most 109.

Theorem 1.1 now states the result outside characteristic two. Corollary 1.2 brings in Reed’s result in characteristic two. The verifier checks that every nonzero coefficient in the 407 normalized polynomials used to split cases is 1 or −1.

## Verification

Run the following commands in this directory before rebuilding the PDF. The scripts use Python 3.10 or later with the standard library and assertions enabled.

```sh
set -e
sha256sum --check SHA256SUMS.txt
python3 -IB verify_mixed_standalone.py
python3 -IB check_witnesses.py
```

`verify_mixed_standalone.py` is part of the proof. It rebuilds the coordinate obstruction on all 20 three-planes and verifies small minors on 3,093 cells from 866 symmetry orbits of 4,986 assignments. Expect 407 splits and 3,500 terminal cases. The calculation uses exact integers and tracks the scalars that must be invertible. It covers characteristic zero and all odd characteristics.

`check_witnesses.py` compares all 324 coefficients of each formula with the ordered product and checks the allowed denominators. The two formulas in `witnesses/` come from [flip-cpd](https://github.com/khoruzhii/flip-cpd/tree/9eeb17f487f14103d7128cf290ae61535d8983b1) at commit `9eeb17f4`. Their [MIT license](witnesses/LICENSE-MIT-flip-cpd) is included. Both programs run offline without any LRAT archives.

## Source and citation

The PDF is a separate download on Zenodo. The source ZIP contains the TeX, bibliography, verification material and a checksum list for the archive contents. To typeset the manuscript from `paper.tex` and `references.bib`, run `tectonic paper.tex`. The deposited PDF was built with Tectonic 0.17.0. A new build may have a different checksum.

Please cite Andrzej Marszałek, *Tensor Rank and Border Rank of a Mixed Matrix Product of Order Three*, Zenodo, version 2 (2026), [10.5281/zenodo.25738820](https://doi.org/10.5281/zenodo.25738820).

The author's material is dedicated to the public domain under [CC0 1.0](LICENSE). The two third-party schemes retain their MIT license.
