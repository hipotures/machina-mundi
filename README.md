![MACHINA MUNDI — machine-checked results on open problems](assets/banner.svg)

Papers on open problems in mathematics, with proofs, source files and reproducible checks.
The catalog links to each preprint or software release and identifies the evidence behind each result.

**Author:** Andrzej Marszałek (Independent Researcher, ORCID
[0009-0006-6148-2965](https://orcid.org/0009-0006-6148-2965)) ·
**License:** CC0 1.0 (public domain), except for [adapted graph code](results/cubic-bipartite-power-of-two-cycles/src/LICENSE) and [third-party matrix product schemes](results/structured-matrix-products-char2-separations/data/certificates-2026-12-28/witnesses/LICENSE-MIT-flip-cpd), which retain their MIT licenses, and [binary tensor orbit data and derived tables](results/binary-tensor-rank-additivity/README.md#data-and-attribution), licensed under CC BY 4.0 ·
[![verify](https://github.com/hipotures/machina-mundi/actions/workflows/verify.yml/badge.svg)](https://github.com/hipotures/machina-mundi/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24588312.svg)](https://doi.org/10.5281/zenodo.24588312)

## Catalog

Newest first. Dates refer to each standalone Zenodo preprint or the GitHub release listed for the paper.
Use the preprint DOI to cite an individual paper.

| Problem | Result | Date and release | Category | Artifacts |
|---|---|---|:-:|---|
| [Matrix multiplication](#matrix-multiplication) | [Breaking the 3n² Barrier for Matrix Multiplication over the Binary Field by Elementary Methods](results/matrix-multiplication-binary-field/) | **30 Dec 2026**<br>[Preprint v2 · DOI](https://doi.org/10.5281/zenodo.25792310) | Proof + Lean 4 | [PDF](results/matrix-multiplication-binary-field/paper.pdf) · [TeX](results/matrix-multiplication-binary-field/paper.tex) · [Lean proof](results/matrix-multiplication-binary-field/lean/BinaryMM/Main.lean) · [Certificate](results/matrix-multiplication-binary-field/certificate-v4.py) · [Checks](results/matrix-multiplication-binary-field/README.md#verification) |
| [Structured matrix multiplication](#structured-matrix-multiplication) | [Lower Bounds for Multiplying Two Symmetric Matrices over Finite Fields](results/symmetric-products-finite-fields/) | **29 Dec 2026**<br>[Preprint v1 · DOI](https://doi.org/10.5281/zenodo.25769996) | Proof + Python | [PDF](results/symmetric-products-finite-fields/paper.pdf) · [TeX](results/symmetric-products-finite-fields/paper.tex) · [Calculator](results/symmetric-products-finite-fields/bounds.py) · [Checks](results/symmetric-products-finite-fields/README.md#verification) |
| [Tensor rank and direct sums](#tensor-rank-and-direct-sums) | [Additivity of Tensor Rank over the Binary Field through Rank Nine](results/binary-tensor-rank-additivity/) | **29 Dec 2026**<br>[Preprint v1 · DOI](https://doi.org/10.5281/zenodo.25759585) | Proof + Python + C++ | [PDF](results/binary-tensor-rank-additivity/paper.pdf) · [TeX](results/binary-tensor-rank-additivity/paper.tex) · [Verifier](results/binary-tensor-rank-additivity/verify.py) · [Checks](results/binary-tensor-rank-additivity/README.md#verification) |
| [Tensor rank over local rings](#tensor-rank-over-local-rings) | [An Unbounded Tensor Rank Separation Between Mixed and Equal Characteristic](results/tensor-rank-mixed-equal-characteristic/) | **29 Dec 2026**<br>[Preprint v1 · DOI](https://doi.org/10.5281/zenodo.25753711) | Proof | [PDF](results/tensor-rank-mixed-equal-characteristic/paper.pdf) · [TeX](results/tensor-rank-mixed-equal-characteristic/paper.tex) · [Python](results/tensor-rank-mixed-equal-characteristic/run.py) · [Checks](results/tensor-rank-mixed-equal-characteristic/README.md#verification) |
| [Structured matrix multiplication](#structured-matrix-multiplication) | [Symmetric Left Multiplication with One Linear Constraint over Semilocal Rings](results/symmetric-matrix-products-semilocal/) | **29 Dec 2026**<br>[Preprint v2 · DOI](https://doi.org/10.5281/zenodo.25739725) | Proof | [PDF](results/symmetric-matrix-products-semilocal/paper.pdf) · [TeX](results/symmetric-matrix-products-semilocal/paper.tex) · [Python](results/symmetric-matrix-products-semilocal/check_hyperplanes.py) · [Checks](results/symmetric-matrix-products-semilocal/README.md#verification) |
| [Structured matrix multiplication](#structured-matrix-multiplication) | [Tensor Rank Lower Bounds for Symmetric and Patterned Matrix Products](results/structured-matrix-products-uniform-bounds/) | **29 Dec 2026**<br>[Preprint v2 · DOI](https://doi.org/10.5281/zenodo.25739178) | Proof | [PDF](results/structured-matrix-products-uniform-bounds/paper.pdf) · [TeX](results/structured-matrix-products-uniform-bounds/paper.tex) · [Python](results/structured-matrix-products-uniform-bounds/check_patterns.py) · [Checks](results/structured-matrix-products-uniform-bounds/README.md#verification) |
| [Structured matrix multiplication](#structured-matrix-multiplication) | [Tensor Rank and Border Rank of a Mixed Matrix Product of Order Three](results/structured-matrix-products-mixed-three/) | **29 Dec 2026**<br>[Preprint v2 · DOI](https://doi.org/10.5281/zenodo.25738820) | Proof + Python | [PDF](results/structured-matrix-products-mixed-three/paper.pdf) · [TeX](results/structured-matrix-products-mixed-three/paper.tex) · [Python](results/structured-matrix-products-mixed-three/verify_mixed_standalone.py) · [Checks](results/structured-matrix-products-mixed-three/README.md#verification) |
| [Structured matrix multiplication](#structured-matrix-multiplication) | [Tensor rank of structured matrix products with and without division by two](results/structured-matrix-products-char2-separations/) | **29 Dec 2026**<br>[v1.11.1](https://github.com/hipotures/machina-mundi/releases/tag/v1.11.1) · [Zenodo](https://doi.org/10.5281/zenodo.25737575) | B | [PDF](results/structured-matrix-products-char2-separations/paper.pdf) · [TeX](results/structured-matrix-products-char2-separations/paper.tex) · [Lean](lean/StructuredMM/LowerBounds) · [Rust](results/structured-matrix-products-char2-separations/src) · [Data](results/structured-matrix-products-char2-separations/data) · [LRAT dataset](https://doi.org/10.5281/zenodo.25730204) |
| [Structured matrix multiplication](#structured-matrix-multiplication) | [Machine-checked tensor rank lower bounds for small structured matrix products](results/structured-matrix-products-lower-bounds/) | **7 Dec 2026**<br>v1.9.0 | B | [PDF](results/structured-matrix-products-lower-bounds/paper.pdf) · [TeX](results/structured-matrix-products-lower-bounds/paper.tex) · [Lean](lean/StructuredMM/LowerBounds) · [Python](results/structured-matrix-products-lower-bounds/src/verify_proof_bundle.py) · [Data](results/structured-matrix-products-lower-bounds/data) · [Zenodo LRAT](https://doi.org/10.5281/zenodo.24905754) |
| [Structured matrix multiplication](#structured-matrix-multiplication) | [Bilinear algorithms for structured matrix products of sizes 4 to 10, with Lean certificates](results/structured-matrix-products-n4-10/) | **2 Dec 2026**<br>v1.8.0 | A (Table 1) | [PDF](results/structured-matrix-products-n4-10/paper.pdf) · [TeX](results/structured-matrix-products-n4-10/paper.tex) · [Lean](lean/StructuredMM) · [Rust/CUDA](results/structured-matrix-products-n4-10/src) · [Python](results/structured-matrix-products-n4-10/verify.py) · [Data](results/structured-matrix-products-n4-10/data) |
| [Octonion multiplication](#octonion-multiplication) | [Octonion multiplication has real tensor rank at most 24](results/octonion-multiplication-rank-24/) | **2 Dec 2026**<br>v1.7.0 · Category A upgrade over `ℤ[1/6]` in v1.11.0 | A / B | [PDF](results/octonion-multiplication-rank-24/paper.pdf) · [TeX](results/octonion-multiplication-rank-24/paper.tex) · [Lean (A: `ℤ[1/6]`)](lean/OctonionMM/OctR24Exact.lean) · [Lean (B: `ℝ`)](lean/OctonionMM/OctR24.lean) · [Rust](results/octonion-multiplication-rank-24/src) · [Python](results/octonion-multiplication-rank-24/verify.py) · [Data](results/octonion-multiplication-rank-24/data) |
| [Octonion multiplication](#octonion-multiplication) | [An explicit rank-25 algorithm for octonion multiplication, with a Lean certificate](results/octonion-multiplication-rank-25/) | **30 Nov 2026**<br>v1.5.1 | A | [PDF](results/octonion-multiplication-rank-25/paper.pdf) · [TeX](results/octonion-multiplication-rank-25/paper.tex) · [Lean](lean/OctonionMM) · [Rust/CUDA](results/octonion-multiplication-rank-25/src) · [Data](results/octonion-multiplication-rank-25/data) |
| [Structured matrix multiplication](#structured-matrix-multiplication) | [Bilinear algorithms for structured 6×6 matrix products, with Lean certificates](results/structured-matrix-products-n6/) | **29 Nov 2026**<br>v1.3.0 | A (upper bounds) | [PDF](results/structured-matrix-products-n6/paper.pdf) · [TeX](results/structured-matrix-products-n6/paper.tex) · [Lean](lean/StructuredMM) · [Rust/CUDA](results/structured-matrix-products-n6/src) · [Data](results/structured-matrix-products-n6/data) |
| [Erdős–Gyárfás](#erdősgyárfás-conjecture) | [Cubic bipartite graphs on at most 88 vertices have a cycle of length 4, 8 or 16](results/cubic-bipartite-power-of-two-cycles/) | **28 Nov 2026**<br>v1.2.0 | B | [PDF](results/cubic-bipartite-power-of-two-cycles/paper.pdf) · [TeX](results/cubic-bipartite-power-of-two-cycles/paper.tex) · [Lean](lean/ErdosGyarfas/CubicBipartite.lean) · [C++](results/cubic-bipartite-power-of-two-cycles/src) · [Python](results/cubic-bipartite-power-of-two-cycles/independent_check.py) · [Data](results/cubic-bipartite-power-of-two-cycles/data) |
| [Erdős–Gyárfás](#erdősgyárfás-conjecture) | [Cycles of length 4, 8, 16 and 32 in censuses of cubic graphs](results/cubic-census-power-of-two-cycles/) | **28 Nov 2026**<br>v1.2.0 | C | [PDF](results/cubic-census-power-of-two-cycles/paper.pdf) · [TeX](results/cubic-census-power-of-two-cycles/paper.tex) · [C++](results/cubic-census-power-of-two-cycles/src) · [Python](results/cubic-census-power-of-two-cycles/check_witnesses.py) · [Data](results/cubic-census-power-of-two-cycles/data) |
| [Erdős–Gyárfás](#erdősgyárfás-conjecture) | [The smallest Tutte–Coxeter lifts without cycles of length 32](results/tutte-coxeter-lifts-without-32-cycles/) | **28 Nov 2026**<br>v1.2.0 | B | [PDF](results/tutte-coxeter-lifts-without-32-cycles/paper.pdf) · [TeX](results/tutte-coxeter-lifts-without-32-cycles/paper.tex) · [Lean](lean/ErdosGyarfas/TutteCoxeter.lean) · [Python](results/tutte-coxeter-lifts-without-32-cycles/encode.py) · [Data](results/tutte-coxeter-lifts-without-32-cycles/data) |
| [Erdős–Gyárfás](#erdősgyárfás-conjecture) | [Small graphs without cycles of length a power of two](results/small-graphs-power-of-two-cycles/) | **27 Nov 2026**<br>v1.0.0 | A | [PDF](results/small-graphs-power-of-two-cycles/paper.pdf) · [TeX](results/small-graphs-power-of-two-cycles/paper.tex) · [Lean](lean/ErdosGyarfas) · [Python](results/small-graphs-power-of-two-cycles/verify.py) · [Data](results/small-graphs-power-of-two-cycles/data) |

**Figures.** Interactive figures for these results are at
[hipotures.github.io/machina-visualis](https://hipotures.github.io/machina-visualis/)
([source](https://github.com/hipotures/machina-visualis)): a gallery that draws every bilinear
scheme in `results/*/data` and re-checks it exactly in the browser, the flip-graph search drawn
as a tree, and figures from the collection.

**Proof** indicates a written proof with optional computational checks.
**Proof + Python** indicates a written argument that depends on a reproducible exact Python calculation.
**Proof + Python + C++** marks a proof using exact computations in both languages.
**Proof + Lean 4** indicates that Lean verifies the main bound and its corollary, including the finite calculation.
Of the seven standalone preprints, the binary matrix multiplication paper includes a Lean formalization.

**Categories.** **A**: every claim is proved by the Lean kernel; no external
computation is trusted. **B**: computer-assisted; Lean proves the reductions
and the soundness of the certificate checkers, while the exhaustive search runs
outside Lean and is reproducible from the published code. **C**: a computation
over published lists of graphs; every positive answer is an explicit object
checked by a separately written program, and no Lean is involved.

Each result has a folder under `results/`. The binary matrix multiplication paper has its own [Lean project](results/matrix-multiplication-binary-field/lean/). The collection libraries are under `lean/`.

## Papers

Newest first · [Back to the catalog](#catalog)

<table>
<tr>
<td width="42%" valign="top"><a href="results/matrix-multiplication-binary-field/paper.pdf"><img src="assets/matrix-multiplication-binary-field/page1.png" alt="First page of Breaking the 3n² Barrier for Matrix Multiplication over the Binary Field by Elementary Methods"></a></td>
<td valign="top">

### [Breaking the 3n² Barrier for Matrix Multiplication over the Binary Field by Elementary Methods](results/matrix-multiplication-binary-field/paper.pdf)

**30 Dec 2026** · Matrix multiplication · Proof + Lean 4 · 13 pages ·
[Zenodo preprint v2, DOI 10.5281/zenodo.25792310](https://doi.org/10.5281/zenodo.25792310)

How many products of linear forms does it take to multiply two arbitrary n × n matrices over 𝔽₂? If rₙ is the least number, the paper proves **lim inf rₙ/n² > 3.112**. Reduction modulo two gives the same lower bound over the integers.

Version 2 adds a Lean 4 proof from the definition of bilinear rank through the finite calculation for 3.112. A separate Lean proof establishes a strict gap above three without the finite calculation.

[PDF](results/matrix-multiplication-binary-field/paper.pdf) · [TeX](results/matrix-multiplication-binary-field/paper.tex) · [Lean proof](results/matrix-multiplication-binary-field/lean/BinaryMM/Main.lean) · [Certificate](results/matrix-multiplication-binary-field/certificate-v4.py) · [Checks](results/matrix-multiplication-binary-field/README.md#verification)

</td>
</tr>
<tr>
<td width="42%" valign="top"><a href="results/symmetric-products-finite-fields/paper.pdf"><img src="assets/symmetric-products-finite-fields/page1.png" alt="First page of Lower Bounds for Multiplying Two Symmetric Matrices over Finite Fields"></a></td>
<td valign="top">

### [Lower Bounds for Multiplying Two Symmetric Matrices over Finite Fields](results/symmetric-products-finite-fields/paper.pdf)

**29 Dec 2026** · Structured matrix multiplication · Proof + Python · 17 pages ·
[Zenodo preprint v1, DOI 10.5281/zenodo.25769996](https://doi.org/10.5281/zenodo.25769996)

How many products of linear forms are needed to compute every entry of AB when A and B are independently variable symmetric matrices? Over 𝔽₂ and ℤ the lower bound is **2n² − O(n<sup>5/3</sup>)**. For every n ≥ 5 the paper also proves the explicit bound **n² + n(n+1)/2**.

At order 100, a sampling argument gives at least **17,048** products over 𝔽₂ and **17,311** over 𝔽₃. The main lower bounds have written proofs. The Python checks reproduce the numerical comparisons and verify fourteen formulas for upper bounds.

[PDF](results/symmetric-products-finite-fields/paper.pdf) · [TeX](results/symmetric-products-finite-fields/paper.tex) · [Verification](results/symmetric-products-finite-fields/README.md#verification) · [Calculator](results/symmetric-products-finite-fields/bounds.py) · [Standalone check](results/symmetric-products-finite-fields/SSn-checks-v1.py)

</td>
</tr>
<tr>
<td width="42%" valign="top"><a href="results/binary-tensor-rank-additivity/paper.pdf"><img src="assets/binary-tensor-rank-additivity/page1.png" alt="First page of Additivity of Tensor Rank over the Binary Field through Rank Nine"></a></td>
<td valign="top">

### [Additivity of Tensor Rank over the Binary Field through Rank Nine](results/binary-tensor-rank-additivity/paper.pdf)

**29 Dec 2026** · Tensor rank and direct sums · Proof + Python + C++ · 10 pages ·
[Zenodo preprint v1, DOI 10.5281/zenodo.25759585](https://doi.org/10.5281/zenodo.25759585)

Can the direct sum of two rank-nine three-way tensors over the binary field be written as a sum of seventeen simple tensors? Their direct sum **always has rank eighteen**, even when the two tensors are different.

A decomposition with seventeen terms would produce six binary linear codes. Counting pairs of codewords with disjoint supports gives a contradiction. The proof uses exact checks on a catalogue of 4 × 4 × 4 tensors. A separate computation verifies the ranks of all **394,776 nonzero orbits**.

[PDF](results/binary-tensor-rank-additivity/paper.pdf) · [TeX](results/binary-tensor-rank-additivity/paper.tex) · [Verification](results/binary-tensor-rank-additivity/README.md#verification) · [Standalone slice check](results/binary-tensor-rank-additivity/profiles.py)

</td>
</tr>
<tr>
<td width="42%" valign="top"><a href="results/tensor-rank-mixed-equal-characteristic/paper.pdf"><img src="assets/tensor-rank-mixed-equal-characteristic/page1.png" alt="First page of An Unbounded Tensor Rank Separation Between Mixed and Equal Characteristic"></a></td>
<td valign="top">

### [An Unbounded Tensor Rank Separation Between Mixed and Equal Characteristic](results/tensor-rank-mixed-equal-characteristic/paper.pdf)

**29 Dec 2026** · Tensor rank over local rings · Proof · 11 pages ·
[Zenodo preprint v1, DOI 10.5281/zenodo.25753711](https://doi.org/10.5281/zenodo.25753711)

Place a binary tensor T in the maximal ideal of either ℤ/4ℤ or the dual numbers over 𝔽₂. If the resulting tensor is a sum of at most 27,226 simple tensors, how large can the binary rank of T be?

The maximum is **at least 81,184** over ℤ/4ℤ and **exactly 81,183** over the binary dual numbers. A relation from the Fano plane accounts for the extra unit in the lower bound.

For each prime p, the difference grows at least as fast as **cₚ√r** for all sufficiently large lengths r. The proof uses point-line incidences and a quotient of a matrix flattening. Five optional Python checks reproduce the finite examples.

[PDF](results/tensor-rank-mixed-equal-characteristic/paper.pdf) · [TeX](results/tensor-rank-mixed-equal-characteristic/paper.tex) · [References](results/tensor-rank-mixed-equal-characteristic/references.bib) · [Verification](results/tensor-rank-mixed-equal-characteristic/README.md#verification)

</td>
</tr>
<tr>
<td width="42%" valign="top"><a href="results/symmetric-matrix-products-semilocal/paper.pdf"><img src="assets/symmetric-matrix-products-semilocal/page1.png" alt="First page of Symmetric Left Multiplication with One Linear Constraint over Semilocal Rings"></a></td>
<td valign="top">

### [Symmetric Left Multiplication with One Linear Constraint over Semilocal Rings](results/symmetric-matrix-products-semilocal/paper.pdf)

**29 Dec 2026** · Structured matrix multiplication · Proof · 9 pages ·
[Zenodo preprint v2, DOI 10.5281/zenodo.25739725](https://doi.org/10.5281/zenodo.25739725)

A symmetric 2 × 2 matrix multiplies a 2 × m matrix subject to one primitive linear equation. Over a nonzero commutative semilocal ring the exact cost is **3m − 1** products, except when the equation has a rank-two coefficient matrix over some two-element residue field. The cost then remains **3m**.

Version 2 proves the same classification over local-global rings, the integers and K[x] for every field K. For a primitive integer constraint, the only test is whether its coefficient matrix has rank two modulo two.

Over every field the geometric border rank is **3m − 1**. For an arbitrary right input space over a field, the ordinary rank is at least **d + q**, where d is the dimension of the space and q is the dimension spanned by its rows.

[PDF](results/symmetric-matrix-products-semilocal/paper.pdf) · [TeX](results/symmetric-matrix-products-semilocal/paper.tex) · [References](results/symmetric-matrix-products-semilocal/references.bib) · [Verification](results/symmetric-matrix-products-semilocal/README.md#verification)

</td>
</tr>
<tr>
<td width="42%" valign="top"><a href="results/structured-matrix-products-uniform-bounds/paper.pdf"><img src="assets/structured-matrix-products-uniform-bounds/page1.png" alt="First page of Tensor Rank Lower Bounds for Symmetric and Patterned Matrix Products"></a></td>
<td valign="top">

### [Tensor Rank Lower Bounds for Symmetric and Patterned Matrix Products](results/structured-matrix-products-uniform-bounds/paper.pdf)

**29 Dec 2026** · Structured matrix multiplication · Proof · 11 pages ·
[Zenodo preprint v2, DOI 10.5281/zenodo.25739178](https://doi.org/10.5281/zenodo.25739178)

Multiplying two symmetric matrices of order n ≥ 2 requires at least **n² + n(n+1)/2 − 2** bilinear multiplications over every field. The bound also holds when the right factor is skew-symmetric off the diagonal with free diagonal.

For n = 4 this gives 24 multiplications. An unrestricted 4 × 4 right factor raises the lower bound to 30. The paper also treats arbitrary nonzero ratios between opposite entries.

Version 2 strengthens the bound for rectangular inputs when the products span fewer dimensions than the row space permits. For example, take a symmetric 3 × 3 matrix and a right factor with columns λe₁, λe₂ and an arbitrary vector in K³. This product requires exactly **11 bilinear multiplications** over every field.

[PDF](results/structured-matrix-products-uniform-bounds/paper.pdf) · [TeX](results/structured-matrix-products-uniform-bounds/paper.tex) · [References](results/structured-matrix-products-uniform-bounds/references.bib) · [Verification](results/structured-matrix-products-uniform-bounds/README.md#verification)

</td>
</tr>
<tr>
<td width="42%" valign="top"><a href="results/structured-matrix-products-mixed-three/paper.pdf"><img src="assets/structured-matrix-products-mixed-three/page1.png" alt="First page of Tensor Rank and Border Rank of a Mixed Matrix Product of Order Three"></a></td>
<td valign="top">

### [Tensor Rank and Border Rank of a Mixed Matrix Product of Order Three](results/structured-matrix-products-mixed-three/paper.pdf)

**29 Dec 2026** · Structured matrix multiplication · Proof + Python · 8 pages ·
[Zenodo preprint v2, DOI 10.5281/zenodo.25738820](https://doi.org/10.5281/zenodo.25738820)

For a symmetric 3 × 3 matrix times a matrix with free diagonal and opposite off-diagonal entries, the geometric border rank is **14** over every field. The ordinary rank is **14** over fields with at least three elements and **15** over 𝔽₂.

Outside characteristic two, a rank-13 degeneration would force the same polynomial space to have dimension at most 109 and at least 110. The second inequality uses an exact Python check of minors on 3,093 parameter cells. Version 2 shows that 110 is the exact minimum when only the 23-dimensional subspace of the multiplication kernel is constrained. In characteristic two the two input spaces coincide, and [Reed’s symmetric result](https://doi.org/10.5281/zenodo.25469924) applies.

[PDF](results/structured-matrix-products-mixed-three/paper.pdf) · [TeX](results/structured-matrix-products-mixed-three/paper.tex) · [References](results/structured-matrix-products-mixed-three/references.bib) · [Verification](results/structured-matrix-products-mixed-three/README.md#verification)

</td>
</tr>
<tr>
<td width="42%" valign="top"><a href="results/structured-matrix-products-char2-separations/paper.pdf"><img src="assets/structured-matrix-products-char2-separations/page1.png" alt="First page of the paper"></a></td>
<td valign="top">

### [Tensor rank of structured matrix products with and without division by two](results/structured-matrix-products-char2-separations/paper.pdf)

**29 Dec 2026** · Structured matrix multiplication · category B · 25 pages ·
[v1.11.1](https://github.com/hipotures/machina-mundi/releases/tag/v1.11.1) · [Zenodo archive, DOI 10.5281/zenodo.25737575](https://doi.org/10.5281/zenodo.25737575)

Computing three cross products with a common vector (`kg₃`) takes
**14 bilinear multiplications** over ℤ[1/2] and every field of characteristic
different from two. It takes **15** over ℤ and 𝔽₂. Every optimal rational
formula therefore uses a coefficient with an even denominator in lowest
terms (Corollary 2.2).

For `ss₃` and `sw₃`, Table 1 gives the paper's bounds of 15 over ℤ
and 13–14 over ℤ[1/2]. For `ss₃`, [Reed's result over 𝔽₃](https://doi.org/10.5281/zenodo.25469924)
and the dyadic formula give the exact rank **14** over ℤ[1/2].
The later [mixed-product preprint](https://doi.org/10.5281/zenodo.25738820) establishes the same exact value for `sw₃`.
For the upper triangle of a product of two symmetric matrices (`st₃`),
inverting two lowers the rank from 11 to 10.

Section 1.3 distinguishes the Lean proofs, the arguments on paper and the
binary lower bounds certified by SAT refutations. The new archives cover
385 roots with 1,236 ordinary and 163 residual LRAT proofs (34.6 GiB).
The Rust verifier uses an external C checker and `zstd`.

[PDF](results/structured-matrix-products-char2-separations/paper.pdf) ·
[TeX](results/structured-matrix-products-char2-separations/paper.tex) ·
[how it is checked](results/structured-matrix-products-char2-separations/README.md) ·
[Lean](lean/StructuredMM/LowerBounds) ·
[Rust](results/structured-matrix-products-char2-separations/src) ·
[data](results/structured-matrix-products-char2-separations/data) ·
[LRAT dataset on Zenodo](https://doi.org/10.5281/zenodo.25730204)

</td>
</tr>
<tr>
<td width="42%" valign="top"><a href="results/structured-matrix-products-lower-bounds/paper.pdf"><img src="assets/structured-matrix-products-lower-bounds/page1.png" alt="First page of the paper"></a></td>
<td valign="top">

### [Machine-checked tensor rank lower bounds for small structured matrix products](results/structured-matrix-products-lower-bounds/paper.pdf)

**7 Dec 2026** · Structured matrix multiplication · category B · 15 pages ·
[v1.9.0, doi:10.5281/zenodo.24919568](https://doi.org/10.5281/zenodo.24919568)

Machine-checked tensor rank lower bounds across all 19 structured matrix
multiplication families of Khoruzhii–Gelß–Pokutta at **n = 2, 3, 4**: all
**19/19** families closed over ℤ and ℚ at n = 2, **13/19** over ℤ (**9/19**
over ℚ) at n = 3, and **2/19** closed at n = 4 (`uu₄` = `ut₄` = **19**) with
SAT/LRAT certifying R_{F₂}(`kt₄`) ≥ **12**. We certify strict characteristic-2
separations (necessary denominator 1/2) on `ss₂`/`sw₂`/`ww₂` (**6** > **5**),
`uk₃` (**11** > **10**), and `st₃` (**11** > **10**), plus the all-fields
dichotomy R_K(`kk₃`) = **8** (char 2) vs. **9** (char ≠ 2).

In core Lean 4.36.0 without Mathlib (120 audited theorems, zero
`native_decide`), the kernel proves zero-garbage corner peeling, F₂ CNF/cube
soundness, all 19 n = 2 lower bounds, and exact char ≠ 2 closures (`kt₃` = 6,
`kk₃` = 9, `uk₃` = 10, `kg₃` = 14). The remaining bounds are backed by 46
serialized algebraic certificates and a 27.14 GB `lrat-check`-verified LRAT
archive on Zenodo (1,747 proofs, 444,069,562 conflicts).

[PDF](results/structured-matrix-products-lower-bounds/paper.pdf) ·
[TeX](results/structured-matrix-products-lower-bounds/paper.tex) ·
[how it is checked](results/structured-matrix-products-lower-bounds/README.md) ·
[Lean](lean/StructuredMM/LowerBounds) ·
[Python](results/structured-matrix-products-lower-bounds/src) ·
[data](results/structured-matrix-products-lower-bounds/data) ·
[Zenodo LRAT](https://doi.org/10.5281/zenodo.24905754)

</td>
</tr>
<tr>
<td width="42%" valign="top"><a href="results/structured-matrix-products-n4-10/paper.pdf"><img src="assets/structured-matrix-products-n4-10/page1.png" alt="First page of the paper"></a></td>
<td valign="top">

### [Bilinear algorithms for structured matrix products of sizes 4 to 10, with Lean certificates](results/structured-matrix-products-n4-10/paper.pdf)

**2 Dec 2026** · Structured matrix multiplication · category A (Table 1) · 9 pages ·
[v1.8.0, doi:10.5281/zenodo.24760753](https://doi.org/10.5281/zenodo.24760753)
(replaces [v1.6.0, doi:10.5281/zenodo.24688884](https://doi.org/10.5281/zenodo.24688884))

Seven entries of the ISSAC 2026 catalog of structured products improve at
n = 4, 5. Five are below every published scheme over ℤ and over ℚ: **45** for
two skew-symmetric 5×5 matrices, with coefficients 0, ±1 (was 48), and
**53**, **58**, **60**, **66** (were 54, 59, 64, 68). Two improve the
published integer schemes: **41** (was 44) and **33** (was 35). The
skew-symmetric Gram product at n = 6 drops from 57 to **55**.

Explicit schemes for all 19 families of the catalog at n = 6, 7, 8 and for five
of them at n = 9, 10, for example **235** instead of the naive 448 for a
symmetric times a skew-symmetric 8×8 matrix. Compared with the best bound that
block splittings and peeling give from published schemes, they are lower in 66
of 67 cells over ℚ. The improvements are theorems of the Lean kernel, as are
two relations between families; every scheme is checked by two independent
exact programs (Rust and dependency-free Python).

[PDF](results/structured-matrix-products-n4-10/paper.pdf) ·
[TeX](results/structured-matrix-products-n4-10/paper.tex) ·
[how it is checked](results/structured-matrix-products-n4-10/README.md) ·
[Lean](lean/StructuredMM) ·
[Rust/CUDA](results/structured-matrix-products-n4-10/src) ·
[data](results/structured-matrix-products-n4-10/data)

</td>
</tr>
<tr>
<td width="42%" valign="top"><a href="results/octonion-multiplication-rank-24/paper.pdf"><img src="assets/octonion-multiplication-rank-24/page1.png" alt="First page of the paper"></a></td>
<td valign="top">

### [Octonion multiplication has real tensor rank at most 24](results/octonion-multiplication-rank-24/paper.pdf)

**2 Dec 2026** · Octonion multiplication · category B · 11 pages ·
[v1.7.0, doi:10.5281/zenodo.24750948](https://doi.org/10.5281/zenodo.24750948)

The product of two octonions needs at most **24** real multiplications, one
fewer than the bound 25 of Jain (2026). The decomposition is invariant under a
group S₃ of automorphisms. It consists of three pairs of terms in a quaternion
subalgebra and three orbits of six terms. By symmetry, the 512 equations for
the decomposition reduce to 88 equations in 88 unknowns. A Krawczyk
certificate proves that these equations have a real solution. The certificate
consists of a dyadic centre, a dyadic approximate inverse of the Jacobian and
a box of radius 2⁻²². The coefficients are real algebraic numbers with no small
minimal polynomials. The ansatz needs 1/2: over ℤ or F₂ it has no solution.

In core Lean without Mathlib, the kernel proves the reduction over every
commutative ring and evaluates the certificate inequalities exactly, in
48 s. Krawczyk's theorem is proved in the paper. A separately written exact
checker repeats every step and checks that the Lean module holds this
certificate.

**Category-A upgrade in v1.11.0**
[`OctR24Exact.lean`](lean/OctonionMM/OctR24Exact.lean) strengthens the v1.7.0
Category-B bound to a fully explicit, kernel-checked **Category-A** algebraic
rank-24 decomposition over **ℤ[1/6]** (`D = 24`, `max|U, V| = 3`, `max|D·W| = 8`,
`nnz = 338`; raw scheme in
[`octonion_r24_d8_Z1_6_D24.txt`](results/octonion-multiplication-rank-24/data/octonion_r24_d8_Z1_6_D24.txt)).
It requires no analytic Krawczyk theorem and proves `oct_bilinear_rank_le_24`
for every commutative ring in which 6 is invertible (`ℚ`, `ℝ`, `ℂ`, etc.) with
only `[propext, Quot.sound]`, while keeping `OctR24.lean` intact for v1.7.0
reproducibility.

[PDF](results/octonion-multiplication-rank-24/paper.pdf) ·
[TeX](results/octonion-multiplication-rank-24/paper.tex) ·
[how it is checked](results/octonion-multiplication-rank-24/README.md) ·
[Lean (A: `ℤ[1/6]`)](lean/OctonionMM/OctR24Exact.lean) ·
[Lean (B: `ℝ`)](lean/OctonionMM/OctR24.lean) ·
[Python](results/octonion-multiplication-rank-24/verify.py) ·
[Rust](results/octonion-multiplication-rank-24/src) ·
[data](results/octonion-multiplication-rank-24/data)

</td>
</tr>
<tr>
<td width="42%" valign="top"><a href="results/octonion-multiplication-rank-25/paper.pdf"><img src="assets/octonion-multiplication-rank-25/page1.png" alt="First page of the paper"></a></td>
<td valign="top">

### [An explicit rank-25 algorithm for octonion multiplication, with a Lean certificate](results/octonion-multiplication-rank-25/paper.pdf)

**30 Nov 2026** · Octonion multiplication · category A · 6 pages ·
[v1.5.1, doi:10.5281/zenodo.24688614](https://doi.org/10.5281/zenodo.24688614)

The product of two octonions needs at most **25** real multiplications with an
explicit algorithm whose coefficients are 0, ±½, ±1, ±2; it is exact over
ℤ[1/2], so it works over ℝ, ℂ and every commutative ring in which 2 is
invertible. Jain (2026) proved 18 ≤ R(T_O) ≤ 25 over ℝ, but the rank-25
decomposition there is known only to exist near a numerical one; the best
explicit algorithm used 30. Also: **30** with coefficients 0, ±1 over every
commutative ring, and **21** over F₃. Version 1.5.0 adds a section showing
that the octonions split over ℚ_ℓ for every prime ℓ, so ℓ-adic lifting cannot
tell them from the split octonions; only the real place can.

The schemes were found by flip-graph search on a GPU over {−1, 0, 1} and F₃
with 3-adic Hensel lifting. Each bound is a theorem of the Lean kernel, with
the octonion product defined by Cayley–Dickson doubling.

[PDF](results/octonion-multiplication-rank-25/paper.pdf) ·
[TeX](results/octonion-multiplication-rank-25/paper.tex) ·
[how it is checked](results/octonion-multiplication-rank-25/README.md) ·
[Lean](lean/OctonionMM) ·
[Rust/CUDA](results/octonion-multiplication-rank-25/src) ·
[data](results/octonion-multiplication-rank-25/data)

</td>
</tr>
<tr>
<td width="42%" valign="top"><a href="results/structured-matrix-products-n6/paper.pdf"><img src="assets/structured-matrix-products-n6/page1.png" alt="First page of the paper"></a></td>
<td valign="top">

### [Bilinear algorithms for structured 6×6 matrix products, with Lean certificates](results/structured-matrix-products-n6/paper.pdf)

**29 Nov 2026** · Structured matrix multiplication · category A (upper bounds) · 5 pages ·
[v1.3.0, doi:10.5281/zenodo.24662710](https://doi.org/10.5281/zenodo.24662710)

The product of two symmetric 6×6 matrices (upper triangle of the result) needs
at most **56 = C(8,3)** multiplications, continuing the published values
4, 10, 20, 35 = C(n+2,3) for n = 2…5. Five more bounds: **49** (U Vᵀ, U, V upper
triangular), **50** (upper triangular algebra), **57** (skew-symmetric),
**68** (wt6) and **41** for integer wt5 (previously 44). The published catalog
stops at n = 5.

The schemes were found by flip-graph search on a GPU over F₂, F₃ and
{−1, 0, 1} and lifted to ℤ or ℚ. Each is a theorem of the Lean kernel, checked
entry by entry against a tensor defined from the matrix definition alone.
Koszul–Young flattenings give lower bounds 26–36 (not formalized).

[PDF](results/structured-matrix-products-n6/paper.pdf) ·
[TeX](results/structured-matrix-products-n6/paper.tex) ·
[how it is checked](results/structured-matrix-products-n6/README.md) ·
[Lean](lean/StructuredMM) ·
[Rust/CUDA](results/structured-matrix-products-n6/src) ·
[data](results/structured-matrix-products-n6/data)

</td>
</tr>
<tr>
<td width="42%" valign="top"><a href="results/cubic-bipartite-power-of-two-cycles/paper.pdf"><img src="assets/cubic-bipartite-power-of-two-cycles/page1.png" alt="First page of the paper"></a></td>
<td valign="top">

### [Every cubic bipartite graph on at most 88 vertices has a cycle of length 4, 8 or 16](results/cubic-bipartite-power-of-two-cycles/paper.pdf)

**28 Nov 2026** · Erdős–Gyárfás conjecture · category B · 8 pages ·
[v1.2.0, doi:10.5281/zenodo.24624865](https://doi.org/10.5281/zenodo.24624865)

A cubic bipartite counterexample needs at least **90** vertices (previously 60
and 70). Graphs with a 6-cycle go through Tranquilli's triangle-rooted search
at a larger cap; graphs of girth at least 10 go through a new search from a
forced 15-block root, which also shows that every cubic bipartite graph of
girth ≥ 10 on at most 88 vertices has a 16-cycle.

About 8·10¹⁰ candidate blocks at the largest cap; every rejection carries a witness cycle checked
separately. The counters match Tranquilli's original program and an
independent Python implementation; the case split and witness soundness are
proved in Lean.

[PDF](results/cubic-bipartite-power-of-two-cycles/paper.pdf) ·
[TeX](results/cubic-bipartite-power-of-two-cycles/paper.tex) ·
[how it is checked](results/cubic-bipartite-power-of-two-cycles/README.md) ·
[Lean](lean/ErdosGyarfas/CubicBipartite.lean) ·
[C++](results/cubic-bipartite-power-of-two-cycles/src) ·
[data](results/cubic-bipartite-power-of-two-cycles/data)

</td>
</tr>
<tr>
<td width="42%" valign="top"><a href="results/cubic-census-power-of-two-cycles/paper.pdf"><img src="assets/cubic-census-power-of-two-cycles/page1.png" alt="First page of the paper"></a></td>
<td valign="top">

### [Cycles of length 4, 8, 16 and 32 in censuses of cubic graphs](results/cubic-census-power-of-two-cycles/paper.pdf)

**28 Nov 2026** · Erdős–Gyárfás conjecture · category C · 6 pages ·
[v1.2.0, doi:10.5281/zenodo.24624865](https://doi.org/10.5281/zenodo.24624865)

All **1,436,474** connected cubic graphs of girth ≥ 9 on 58–64 vertices have a
16-cycle. Every graph in the census of cubic vertex-transitive graphs up to
1280 vertices (**111,360** graphs) and in Conder's list of cubic symmetric
graphs up to 10,000 vertices (**3,815** graphs) has a cycle of length 4, 8, 16
or 32.

A 32-cycle is needed by 100 vertex-transitive graphs (smallest: 180 vertices)
and by 689 symmetric graphs (smallest: C1050.1). Among symmetric graphs this
share grows from 1% below 1280 vertices to 25% near 10,000. Every cycle is
checked by a separate program that reads the census files itself.

[PDF](results/cubic-census-power-of-two-cycles/paper.pdf) ·
[TeX](results/cubic-census-power-of-two-cycles/paper.tex) ·
[how it is checked](results/cubic-census-power-of-two-cycles/README.md) ·
[C++](results/cubic-census-power-of-two-cycles/src) ·
[data](results/cubic-census-power-of-two-cycles/data)

</td>
</tr>
<tr>
<td width="42%" valign="top"><a href="results/tutte-coxeter-lifts-without-32-cycles/paper.pdf"><img src="assets/tutte-coxeter-lifts-without-32-cycles/page1.png" alt="First page of the paper"></a></td>
<td valign="top">

### [The smallest Tutte–Coxeter lifts without cycles of length 32](results/tutte-coxeter-lifts-without-32-cycles/paper.pdf)

**28 Nov 2026** · Erdős–Gyárfás conjecture · category B · 6 pages ·
[v1.2.0, doi:10.5281/zenodo.24624865](https://doi.org/10.5281/zenodo.24624865)

The graphs behind f_δ≥3(5) ≤ 345 and f_cubic(5) ≤ 370 replace each vertex of
the Tutte–Coxeter graph by a small gadget. Among all **18³⁰** such lifts with
the gadgets H7, H8\*, H15, none without a 32-cycle has fewer than **345**
vertices, and none of the cubic ones fewer than **370**: both constructions are
optimal in their family.

A double-counting identity over the 90 eight-cycles (proved in Lean) leaves
three cases; CaDiCaL refutes them in 58 formulas, and drat-trim checks every
proof. An independent test suite compares the encoding with 300 lifts built as
graphs.

[PDF](results/tutte-coxeter-lifts-without-32-cycles/paper.pdf) ·
[TeX](results/tutte-coxeter-lifts-without-32-cycles/paper.tex) ·
[how it is checked](results/tutte-coxeter-lifts-without-32-cycles/README.md) ·
[Python](results/tutte-coxeter-lifts-without-32-cycles) ·
[results](results/tutte-coxeter-lifts-without-32-cycles/data/results.json)

</td>
</tr>
<tr>
<td width="42%" valign="top"><a href="results/small-graphs-power-of-two-cycles/paper.pdf"><img src="assets/small-graphs-power-of-two-cycles/page1.png" alt="First page of the paper"></a></td>
<td valign="top">

### [Small graphs without cycles of length a power of two](results/small-graphs-power-of-two-cycles/paper.pdf)

**27 Nov 2026** · Erdős–Gyárfás conjecture · category A · 9 pages ·
[v1.0.0, doi:10.5281/zenodo.24588313](https://doi.org/10.5281/zenodo.24588313)

A new eight-vertex gadget gives graphs of minimum degree 3 on **73** vertices
without cycles of length 4, 8, 16, and on **345** vertices without cycles of
length 4, 8, 16, 32 (the best cubic graphs have 78 and 370). A source-packing
theorem applied to Poláček's 702-vertex cubic graph of girth 16 gives a cubic
graph on **10,498** vertices without cycles of length 4, 8, 16, 32, 64.

Every statement, including the girth of the 702-vertex graph, is a theorem of
the Lean kernel; `#print axioms` shows only `propext`, `Classical.choice`,
`Quot.sound`.

[PDF](results/small-graphs-power-of-two-cycles/paper.pdf) ·
[TeX](results/small-graphs-power-of-two-cycles/paper.tex) ·
[Lean](lean/ErdosGyarfas) ·
[checker](results/small-graphs-power-of-two-cycles/verify.py) ·
[data](results/small-graphs-power-of-two-cycles/data) ·
[certificates](results/small-graphs-power-of-two-cycles/certificates)

</td>
</tr>
</table>

---

## Matrix multiplication

[The preprint](https://doi.org/10.5281/zenodo.25792310) studies ordinary bilinear rank for two unrestricted square matrices over the binary field. It relates the average rank in a matrix space to restrictions on its rows and columns. Exterior powers then bound the cost of a projection and its kernel together.

The [Lean project](results/matrix-multiplication-binary-field/lean/) proves Theorem 1 and Corollary 2. The kernel checks 7,349 subtrees and 7,348 joins in the cover from Section 8. The [Python certificate](results/matrix-multiplication-binary-field/certificate-v4.py) reproduces the finite calculation. Section 9 studies a single symmetric branch of the inequalities and lies outside the formalization. The proof gives no explicit starting order for the asymptotic bound.

---

## Tensor rank and direct sums

For three-way tensors over 𝔽₂, [the preprint](https://doi.org/10.5281/zenodo.25759585) proves that the rank of the direct sum equals the sum of the ranks whenever **one rank is at most eight** or **both ranks are at most nine**. A counterexample using two copies of the same tensor therefore requires rank at least ten per copy.

The [full verification](results/binary-tensor-rank-additivity/README.md#verification) combines an orbit count with a test that separates all representatives. It reconstructs the supplied decompositions and checks the slice conditions used in the proof. The [standalone Python script](results/binary-tensor-rank-additivity/profiles.py) checks 25,020 slices on the 556 rank-nine representatives using embedded data. The full verification also establishes completeness and exact ranks.

---

## Tensor rank over local rings

Let R be a commutative local ring of length two with residue field k and maximal ideal generated by π. Among tensors T over k for which πT has rank at most r over R, what is the largest possible rank of T over k?

[The preprint](https://doi.org/10.5281/zenodo.25753711) expresses this maximum for any number of factors d ≥ 3 in terms of zero-sum relations and their obstructions to lifting. For three factors and each prime p, the maximum in characteristic p² exceeds that for k[ε]/(ε²) by at least cₚ√r for all sufficiently large r. Here cₚ is positive and independent of k.

The [verification scripts](results/tensor-rank-mixed-equal-characteristic/README.md#verification) check both constructions at length 27,226, including all three pair dimensions. The rank comparison follows from the written proof.

---

## Erdős–Gyárfás conjecture

> **Conjecture (Erdős–Gyárfás, 1995).** Every finite simple graph with minimum
> degree at least 3 contains a cycle whose length is a power of two.

`f_δ≥3(k)` and `f_cubic(k)` denote the least order of a graph with minimum
degree at least 3 (respectively, a cubic graph) that has no cycle of length
4, 8, …, 2^k.

| Bound | Previous | Lean theorem | Notes |
|---|---|---|---|
| f_δ≥3(4)&nbsp;≤&nbsp;**73** | 78 (cubic; Exoo, Ripatti) | `f_delta3_4_le_73`, `f_delta3_4_le_73_alt` | new gadget H8\* |
| f_δ≥3(5)&nbsp;≤&nbsp;**345** | 370 (cubic; Henry 2026) | `f_delta3_5_le_345` | new |
| f_cubic(6)&nbsp;≤&nbsp;**10,498** | 10,522 (Henry&nbsp;2026, conditional) | `f_cubic_6_le_10498` | source-packing theorem; girth of the 702-vertex base proved in Lean |
| f_cubic(5)&nbsp;≤&nbsp;370 | Henry 2026 (first) | `f_cubic_5_le_370` | independent rediscovery; formal proof |
| f_cubic(4)&nbsp;≤&nbsp;78 | Exoo | `f_cubic_4_le_78` | formal proof of a known bound |

The cycle-projection lemma for gadget lifts and the gadgets H7 and H15 are due
to García (2026) and Henry (2026); this repository formalizes them. All
category-A witnesses are proved 2-connected.

| Lower bound | Previous | Status | Notes |
|---|---|---|---|
| a cubic bipartite graph without C4, C8, C16 has ≥ **90** vertices | 60 (Tranquilli), 70 (Zhuge) | category B, preprint v1.2.0 | Lean: case split and witness soundness |
| a lift of the Tutte–Coxeter graph by H7, H8\*, H15 without C32 has ≥ **345** vertices (≥ **370** if cubic) | — | category B, preprint v1.2.0 | Lean: counting identity; SAT with drat-trim-checked DRAT proofs |

| Census | Graphs | Result | Status |
|---|--:|---|---|
| cubic, girth ≥ 9, 58–64 vertices | 1,436,474 | all have C16 | category C, preprint v1.2.0 |
| cubic vertex-transitive, ≤ 1280 vertices | 111,360 | all have C4, C8, C16 or C32; 100 need C32 | category C, preprint v1.2.0 |
| cubic symmetric, ≤ 10,000 vertices | 3,815 | all have C4, C8, C16 or C32; 689 need C32 | category C, preprint v1.2.0 |

## Structured matrix multiplication

> **Problem.** What is the tensor rank (the least number of multiplications of
> a bilinear algorithm) of the product of two structured n×n matrices
> (triangular, symmetric, skew-symmetric)? Khoruzhii, Gelß and Pokutta
> (ISSAC 2026) catalogue schemes for n ≤ 5.

**Standalone preprints, 29 December 2026**

- [Two symmetric inputs over finite fields](https://doi.org/10.5281/zenodo.25769996) gives a binary lower bound of 2n² − O(n<sup>5/3</sup>) for the full product. The [calculator](results/symmetric-products-finite-fields/bounds.py) gives bounds at individual sizes.
- [One linear constraint](https://doi.org/10.5281/zenodo.25739725) gives the exact cost of symmetric left multiplication at width m over semilocal and local-global rings, ℤ and K[x].
- [General lower bounds](https://doi.org/10.5281/zenodo.25739178) cover all dimensions n ≥ 2 and every field, including characteristic two.
- [The mixed product of order three](https://doi.org/10.5281/zenodo.25738820) closes the earlier 13–14 interval for `sw₃` at 14 over ℤ[1/2] and all fields of characteristic different from two.

**Earlier results by release**

| Bound | Previous | Lean theorem | Notes |
|---|---|---|---|
| R(st6)&nbsp;≤&nbsp;**56** over ℤ[1/2] | 63 (announced, no scheme) | `st6_rank_le_56` | 56 = C(8,3); catalog: C(n+2,3) for n ≤ 5 |
| R(wt6)&nbsp;≤&nbsp;**68** over ℤ[1/14] | 77 (announced) | `wt6_rank_le_68` | |
| R(kt6)&nbsp;≤&nbsp;**57** over ℤ | — | `kt6_rank_le_57` | skew-symmetric factors |
| R(ut6)&nbsp;≤&nbsp;**49**, coefficients ±1 | 50 (announced) | `ut6_rank_le_49` | U Vᵀ, U and V upper triangular |
| R(uu6)&nbsp;≤&nbsp;**50**, coefficients ±1 | 51 (announced) | `uu6_rank_le_50` | upper triangular algebra |
| R(wt5)&nbsp;≤&nbsp;**41**, coefficients ±1 | 44 over ℤ (40 over ℚ) | `wt5_rank_le_41` | |

Sizes 4 to 10 (v1.8.0; `xy` is X(a)·Y(b) with kinds `g` general, `u` upper
triangular, `s` symmetric, `w` skew-symmetric off the diagonal, `k`
skew-symmetric; `xt` is the upper triangle of X(a)·X(b)ᵀ):

| Bound | Previous | Lean theorem | Notes |
|---|---|---|---|
| R(kk5)&nbsp;≤&nbsp;**45**, coefficients ±1 | 48 | `kk5_rank_le_45` | 47 over ℤ[1/2] in v1.6.0 |
| R(uw5)&nbsp;≤&nbsp;**53**, coefficients ±1 | 54 | `uw5_rank_le_53` | |
| R(ss5)&nbsp;≤&nbsp;**58** over ℚ | 59 (58 announced over F₃) | `ss5_rank_le_58` | |
| R(sw5)&nbsp;≤&nbsp;**60** over ℤ[1/2] | 64 (61 announced) | `sw5_rank_le_60` | |
| R(ww5)&nbsp;≤&nbsp;**66** over ℚ | 68 (67 announced) | `ww5_rank_le_66` | |
| R(sw4)&nbsp;≤&nbsp;**33**, coefficients ±1 | 35 over ℤ (31 over ℚ) | `sw4_rank_le_33` | |
| R(kt6)&nbsp;≤&nbsp;**55**, coefficients ±1 | 57 (v1.3.0) | `kt6_rank_le_55` | |

Table 2 of that paper gives schemes for all 19 families at n = 6, 7, 8 and five
at n = 9, 10, checked by two exact programs, not in Lean. Table 3 compares each
with the best bound from published schemes by 2×2 block splittings and peeling:
lower in 66 of 67 cells over ℚ (equal for ul8) and in 61 of 63 over ℤ. For st_n
an explicit construction gives C(n+2, 3) over ℤ[1/2] (checked for n ≤ 14).
Newer, automatically checked values are in the
[live catalog](https://hipotures.github.io/machina-visualis/bilinear/live-catalog.html). Lean also
proves R(ug_n) = R(gt_n) for every n (`ug_gt_same_length`) and, for n ≤ 10,
that deleting the diagonal of a `w`-type factor keeps the rank bound
(`kg_le_wg`, `kk_le_ww`).

Lower bounds (border rank, Koszul–Young flattenings, not formalized): st6, wt6
≥ 35; ut6, uu6 ≥ 30 (uu6 ≥ 36 for rank, Alder–Strassen); kt6 ≥ 26.

Machine-checked lower bounds at n = 2, 3, 4 (category B; `lean/StructuredMM/LowerBounds`,
120 audited theorems, 46 serialized Python algebraic certificates, plus 27.14 GB of
LRAT proofs across 1,747 checked proofs and 444,069,562 conflicts at
[doi:10.5281/zenodo.24905754](https://doi.org/10.5281/zenodo.24905754)):

| Result | Field | Lean / Proof artifact | Notes |
|---|---|---|---|
| All 19 families at n = 2 closed (19/19 over ℤ and ℚ) | arbitrary field / ℚ / ℤ (char-2 sep `ss₂`/`sw₂`/`ww₂`: R_ℤ = R_{F₂} = **6** > **5** = R_ℚ) | 19/19 `*_2_rank_ge_*` + `ss2_charNe2_exact_rank_5` (Lean) + `G3` LRAT | all 19 arbitrary-field lower bounds in Lean; `G3` certifies R_{F₂} = 6 on `ss₂`/`sw₂`/`ww₂` |
| R(`uu₃`) = R(`ut₃`) = **10**, R(`ul₃`) = **13**, R(`ug₃`) = R(`gt₃`) = **17** | arbitrary field | `uu3_rank_ge_10`, `ut3_rank_ge_10`, `ul3_rank_ge_of_mm222`, `ug3_rank_ge_of_mm223`, `gt3_rank_ge_of_mm223` + `G2` LRAT | zero-garbage corner peeling in Lean (`ul₃`/`ug₃`/`gt₃` reduce to ⟨2,2,2⟩ and ⟨2,2,3⟩) |
| R(`kt₃`) = **6**, R(`kk₃`) = **8** (char 2) / **9** (char ≠ 2), R(`uk₃`) = **10** (char ≠ 2), R(`kg₃`) = **14** (char ≠ 2) | arbitrary field (char ≠ 2 / char 2) | `kt3_charNe2_exact_rank_6`, `kk3_char2_exact_rank_8`, `kk3_charNe2_exact_rank_9`, `uk3_charNe2_exact_rank_10`, `kg3_charNe2_exact_rank_14` + `G4` LRAT | full Lean kernel proofs (zero `native_decide`); `G4` closes `kt₃` over F₂ and cross-checks `kk₃` |
| R_{F₂}(`us₃`) = R_{F₂}(`uw₃`) = **14**, R_{F₂}(`uk₃`) = **11**, R_{F₂}(`sk₃`) = **11**, R_{F₂}(`st₃`) = R_{F₂}(`wt₃`) = **11** | F₂ (lifts to ℤ) | Lean peeling/CNF soundness + `G5`–`G8` LRAT | 13/19 families at n = 3 closed over ℤ (9/19 over ℚ); char-2 separations `uk₃` (11 > 10) and `st₃` (11 > 10) |
| R(`uu₄`) = R(`ut₄`) = **19**; R_{F₂}(`kt₄`) ≥ **12**; 7 further n = 4 families beat Koszul (e.g. `uk₄` ≥ **20**, `ul₄` ≥ **21**) | arbitrary field / F₂ / ℚ | `uu4_rank_ge_of_mm222`, `ut4_rank_ge_of_mm222`, `kt4_peel_to_kt4_d2_f2` + `G1`/`G2`/`G9` LRAT + Py certs | 2/19 closed at n = 4 over every field; `G9` (1,648,732 conflicts) recovers `kt₄` ≥ 12 over F₂ |

[Tensor rank of structured matrix products with and without division by two](results/structured-matrix-products-char2-separations/)
first appeared in v1.11.0 and was revised in v1.11.1 (category B).
Here K denotes any field of characteristic
different from two, including characteristic zero, and D denotes ℤ[1/2].

| Product | Rank or bounds | Proof provenance | Notes |
|---|---|---|---|
| `kg₃` | **15** over ℤ and 𝔽₂, **14** over D and K | Lean (`kg3_charNe2_exact_rank_14`), LRAT (`kg3_f2_r13_m0 → r14_m1`), integral formula checked outside Lean | The complex border rank is also 14 (Remark 3.2). |
| `ss₃`, `sw₃` | Paper bounds of **15** over ℤ and 𝔽₂, **13–14** over D and K | LRAT (`ss3_f2_r12_m0 → r13_m1 → r14_m1`), Lean witnesses and the exchange proof in §3.4 | [Reed](https://doi.org/10.5281/zenodo.25469924) gives 14 for `ss₃` over K, hence also over D using the dyadic witness. Every optimal rational formula needs an even denominator (Corollary 2.2). |
| `ww₃` | **15** over ℤ and 𝔽₂, **13–15** over D and 𝔽₃, **12–15** over K | Binary reduction to `ss₃`, Lean integral witness and the pencil bound in §3.3 | Lean (`F3Rank13.lean`) proves the lower bound of 13 over 𝔽₃ for `ss₃`, `sw₃` and `ww₃`. It transfers to D by reduction. |
| `st₃`, `wt₃` | Both **11** over ℤ and 𝔽₂. Over D and K, **10** for `st₃` and **10–11** for `wt₃`. | Lean (`TriangularCores.lean`), 𝔽₃ LRAT corroboration, v1.9.0 group `G8` and integral formulas | Two corner peels leave cores of rank 8 over K. |
| `kt₄` | **14–15** over ℤ and 𝔽₂ | Unpeeled LRAT (`kt4_f2_r12_m0 → r13_m1`, `stab-h-v2`) and integral formula | The tested two-step and one-step peeling arguments reach at most 12 and 13, respectively. |

The [verification guide](results/structured-matrix-products-char2-separations/README.md)
documents the Lean declarations, the Rust verifier and its external C checker
and `zstd`. The 13 archive reports record 385/385 closed roots, 1,236 ordinary
and 163 residual proofs (1,399 total), with no failed or missing proofs.

---

## Octonion multiplication

> **Problem.** What is the tensor rank (the least number of multiplications of
> a bilinear algorithm) of octonion multiplication? Over ℝ it lies between 18
> and 24. The lower bound and the earlier upper bound 25 are due to Jain
> (arXiv:2608.16649, 2026); the upper bound 24 is below (v1.7.0).

| Bound | Previous | Lean theorem | Notes |
|---|---|---|---|
| R(T_O)&nbsp;≤&nbsp;**25** over ℤ[1/2] | 25 over ℝ, not explicit (Jain); 30 explicit (Cariow–Cariowa) | `oct_rank_le_25` | coefficients 0, ±½, ±1, ±2 |
| R(T_O)&nbsp;≤&nbsp;**30** over ℤ | 30 (Cariow–Cariowa) | `oct_rank_le_30` | coefficients 0, ±1; every commutative ring |
| R(T_O)&nbsp;≤&nbsp;**21** over F₃ | — | `oct_rank_le_21_mod3` | split octonions; does not lift to ℤ₃ |
| R(T_O)&nbsp;≤&nbsp;**24** over ℤ[1/6] | 24 over ℝ, Krawczyk (v1.7.0) | `OctR24Exact.oct_bilinear_rank_le_24` (**category A**, in v1.11.0) | explicit rational scheme (`D = 24`, `max\|U,V\| = 3`, `max\|D·W\| = 8`, `nnz = 338`); holds over every `ℤ[1/6]`-algebra (`ℚ`, `ℝ`, `ℂ`) with no analytic theorem |
| R(T_O)&nbsp;≤&nbsp;**24** over ℝ | 25 over ℝ (Jain) | `oct_r24_certificate` (category B, v1.7.0) | S₃-symmetric; real algebraic coefficients; Krawczyk certificate, theorem proved in the paper; the ansatz needs 1/2 (`oct_r24_two_unit`); preserved for v1.7.0 reproducibility |

Lower bounds: 18 over ℝ (Jain, formalized in Lean with Mathlib); over ℂ,
Koszul–Young flattenings give only border rank ≥ 14 (not formalized).

---
## Verification

Every push runs [`verify.yml`](.github/workflows/verify.yml):

1. **Kernel build.** `lake build` checks the libraries under `lean/` (Lean 4.36.0, no Mathlib,
   about a minute for `ErdosGyarfas`, about five more for `StructuredMM`,
   about one more for `OctonionMM`).
2. **Axiom audit.** [`scripts/check_axioms.py`](scripts/check_axioms.py) runs
   `#print axioms` over [`lean/Audit.lean`](lean/Audit.lean) and accepts only
   `propext`, `Classical.choice`, `Quot.sound`.
3. **Forbidden constructs.** [`scripts/check_forbidden.py`](scripts/check_forbidden.py)
   rejects `sorry`, `native_decide`, `implemented_by`, `extern` and `axiom` in
   the code of all three libraries.
4. **Independent checks.** For category A, each result's `verify.py` rebuilds
   the constructions from data extracted from the Lean sources and checks them
   with separately written code. For category B, CI runs the independent
   reimplementation and the search programs at small caps; the full computation
   is reproduced with `reproduce.py` (see the result's README). For category C,
   CI runs the checker's negative controls and a small search; the census
   computation is reproduced with `run_census.py`. For the Tutte–Coxeter lifts,
   CI runs the encoding tests and the smallest SAT case with its DRAT check;
   `prove.py` reproduces all cases. For the octonion rank-24 certificate, CI
   runs the independent exact checker `verify.py`. That run also confirms that
   the Lean module holds this certificate. For the structured products of sizes
   4 to 10, CI runs the dependency-free checker `verify.py` on all 204 scheme
   files of the catalog snapshot (with their SHA-256 checksums) and the
   self-test of `compute_baselines.py`, which recomputes the block bounds. For
   the structured-matrix-products lower bounds (`n = 2, 3, 4`), CI runs both
   Mode A (offline SHA-256 + witness + all 46 serialized algebraic certificates
   via `verify_proof_bundle.py`) and Mode B (independent `lrat-check` replay of
   the `G4` `kt₃`/`kk₃` LRAT archive fetched from Zenodo and verified by
   SHA-256). For the characteristic-2 separations and odd-characteristic bounds
   (`structured-matrix-products-char2-separations`), CI runs the standalone Rust
   verifier unit test suite (`cargo test --release --locked` in
   `results/structured-matrix-products-char2-separations/src/`) and validates
   all 13 strict-closure JSON manifests, acyclic `m0 → m1` predecessor chains,
   and 11 witness SHA-256 digests offline via `check_manifests.py`.
5. **Standalone preprints.** The `preprints` job checks the file digests and runs
   the checks for all seven papers. These include the integer cover and regeneration of the Lean
   sources for binary matrix multiplication, the finite-field bounds and fourteen
   symmetric product formulas, the five local-ring checks, the exact
   minor calculation for `sw₃` and the Python and C++ verifiers for binary tensor additivity.
   The verification sections in the individual folders describe the scope of each check.
   The [separate build with Mathlib](results/matrix-multiplication-binary-field/lean/README.md)
   checks the binary matrix multiplication proof locally.

To reproduce locally:

```bash
cd lean && lake build && cd ..
python3 scripts/check_axioms.py
python3 scripts/check_forbidden.py
python3 results/small-graphs-power-of-two-cycles/verify.py
```

## Use of AI

These results were obtained with substantial help from AI systems, mainly
Gemini (Google, via Antigravity CLI), Codex (OpenAI),
and (for earlier v1.0–v1.9 releases) Claude (Anthropic, via Claude Code). AI
systems are not authors. Category-A statements are checked by the Lean kernel.
The author takes responsibility for the statements, their attribution, and
their presentation.

## Citation

For an individual preprint, use its DOI in the [catalog](#catalog).
For the software collection, see [`CITATION.cff`](CITATION.cff) and the [Machina Mundi archive](https://doi.org/10.5281/zenodo.24588312).
