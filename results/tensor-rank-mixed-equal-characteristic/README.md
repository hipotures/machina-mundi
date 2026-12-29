# An Unbounded Tensor Rank Separation Between Mixed and Equal Characteristic

Andrzej Marszałek · 29 December 2026 · [Preprint v1 and PDF on Zenodo](https://doi.org/10.5281/zenodo.25753711) · [Machina Mundi](https://github.com/hipotures/machina-mundi)

Two local rings of length two can have the same residue field and give different answers to the following question. If πT is a sum of at most r simple tensors over the ring, how large can the tensor rank of T be over the residue field? Here π generates the maximal ideal.

For three factors and each prime p, the maximum in characteristic p² exceeds the maximum over the dual numbers by at least **cₚ√r** for all sufficiently large r. The constant cₚ is positive and independent of the residue field. At r = 27,226 the maximum is **at least 81,184** over ℤ/4ℤ and **exactly 81,183** over 𝔽₂[ε]/(ε²).

The separately downloadable manuscript in `paper.pdf` contains all proofs, including the equal-characteristic calculation for lengths of the form N² + 1. The checks are optional. No database or external certificate is needed.

## Verification

Before rebuilding the PDF, run the following commands in this directory.

```sh
set -e
sha256sum --check SHA256SUMS.txt
python3 -IB run.py
```

The runner uses Python 3.10 or later with the standard library. It invokes each script in an isolated interpreter with assertions enabled, stops on the first failure and prints `PASS 5 scripts` on success. A reference run is in `results.txt`.

| Script | What it verifies |
|---|---|
| `checks/incidence.py` | Linearized incidence equations, equilibrium weights, the zero sum of all tensor coordinates and the obstruction pairing for projective planes and addition chains. |
| `checks/circuit.py` | The construction in Lemma 3.2 and Proposition 3.1 for integer programs, including multiplication, repeated residues, signed values, and one integer with two distinct prime divisors of valuation one. |
| `checks/fano.py` | The 28-term relation of Section 7, the pair dimensions 25, 14 and 14, the dimension 146 of the space of variations, its increase to 147 on adjoining the leading tensor, and the integer contraction 18. |
| `checks/check_global.py` | The 46-term balanced relation, the arrow schedule, the projected terms in the original Fano blocks, vanishing of the tensor sum, and all pair dimensions after selected prefixes, including the full 4,228 operations for N = 165. |
| `checks/check_dual.py` | The construction and the integer inequalities of Proposition 7.1 for N from 1 to 20 and for N = 165. The construction uses the incoming star and shares the binary linear algebra routines of the preceding script. |

At length 27,226 both lists of triples have factor dimensions 165 and pair dimensions 27,061 in each position. The sum of those pair dimensions is 81,183. The obstruction contributes at least one further unit in the mixed case. The passage from these invariants to tensor rank uses Theorem 2.1, the projection argument and the upper bound in Proposition 7.1. The scripts do not search all tensor decompositions or materialize a dense tensor of side 27,226.

## Build the paper

The source is UTF-8. The published PDF was compiled with Tectonic 0.17.0 using the XeTeX engine and the AMS article class.

```sh
tectonic paper.tex
```

The first run of Tectonic may require access to its TeX package bundle. If the required files are already cached, use `tectonic -C paper.tex`. Bibliographic entries are included in the source so a separate BibTeX run is unnecessary. The file `references.bib` contains the same eight works for import into a reference manager.

The Zenodo source ZIP includes the sources, checks and reference output. Its checksum list covers the archive contents. The repository copy also includes the PDF and its checksum. Rebuilding the PDF may change its checksum.

## Citation

Andrzej Marszałek, *An Unbounded Tensor Rank Separation Between Mixed and Equal Characteristic*, Zenodo, version 1 (2026), [10.5281/zenodo.25753711](https://doi.org/10.5281/zenodo.25753711).

The author's material is dedicated to the public domain under [CC0 1.0](LICENSE).
