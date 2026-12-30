# Breaking the 3n² barrier for matrix multiplication over the binary field by elementary methods

**Andrzej Marszałek** · Independent Researcher · [ORCID](https://orcid.org/0009-0006-6148-2965)

[Preprint v2, 30 December 2026](https://zenodo.org/records/25792310) ·
[DOI 10.5281/zenodo.25792310](https://doi.org/10.5281/zenodo.25792310) ·
[PDF](https://zenodo.org/records/25792310/files/matrix-multiplication-binary-field.pdf) ·
[Source ZIP with Lean proof](https://zenodo.org/records/25792310/files/matrix-multiplication-binary-field-source.zip)

[Main theorem in Lean](lean/BinaryMM/Main.lean) · [Proof guide](lean/README.md) ·
[LaTeX](paper.tex) · [Python certificate](certificate-v4.py) · [Reference output](results.txt)

Let rₙ be the smallest number of products of linear forms needed to
multiply two arbitrary n × n matrices over 𝔽₂. Theorem 1 proves
**lim inf rₙ/n² > 3.112** as n tends to infinity. Corollary 2 extends
this bound to the integers and to any commutative ring with identity
that admits a unital surjection onto 𝔽₂. The argument gives no explicit
starting order for the asymptotic inequality.

## What changed in version 2

Version 2 adds a Lean 4 proof of Theorem 1 and Corollary 2 and a guide
to the formalization on pages 12–13. The mathematical statements, the
arguments in Sections 1–9 and the Python certificate are unchanged from
[version 1](https://doi.org/10.5281/zenodo.25776718).

* [Formula.lean](lean/BinaryMM/Formula.lean) defines the minimum length
  of a bilinear formula for the product of two arbitrary matrices.
* [Qualitative.lean](lean/BinaryMM/Qualitative.lean) proves a strict gap
  above three without using the finite cover.
* [Reduction.lean](lean/BinaryMM/Reduction.lean) derives the necessary
  real inequalities from a hypothetical failure of the main bound.
  [Finite.lean](lean/BinaryMM/Finite.lean) uses the verified cover to
  rule out a solution. The proof of the bound starts from the matrix
  problem and includes the integer rounding arguments in Section 8.
* Section 9 treats one symmetric branch of the inequalities. This
  separate optimization lies outside the formalization and supplies
  no additional bound on bilinear rank.

## Verification

First check the files from the directory containing this README.

~~~sh
sha256sum --check SHA256SUMS.txt
~~~

### Lean proof

Install elan and use the pinned toolchain and Mathlib revision in
[lean/](lean/). The archive contains all generated sources. The first
command below fetches the dependency cache for a new installation.
The build itself can run offline once the dependencies are available.

~~~sh
cd lean
lake exe cache get
export LEAN_NUM_THREADS=2
lake build BinaryMM
lake env lean Audit.lean
lake build BinaryMM.Main
lake env lean FiniteAudit.lean
cd ..
~~~

The last audit prints the type of `BinaryMM.binary_liminf` and the
axiom dependencies of the main declarations. See the [proof guide](lean/README.md)
for the expected outputs, generator, clean build details and resource settings.

### Standalone Python certificate

Run with Python 3.10 or later and assertions enabled. Only the standard
library is required.

~~~sh
python3 -IB certificate-v4.py | diff -u results.txt -
~~~

The checker visits 64,617 outer nodes, performs 359,237 inner tests and
records 127,317 exclusions in the completed cover. It also checks two
rational signs for Section 9. The Python check assumes the mathematical
reduction. The Lean proof verifies that reduction and checks the cover
using kernel computation. The script name preserves its review identifier.

## Typesetting and license

Run `tectonic paper.tex` with the TeX bundle available. The bibliography
is included in the source. The Zenodo ZIP contains the source files and
their SHA-256 manifest. The PDF is a separate download. The repository
manifest includes the PDF.

The author dedicates the paper, Lean sources, verification scripts and
reference outputs to the public domain under [CC0 1.0](LICENSE).
External dependencies retain their respective licenses.

## Citation

Andrzej Marszałek (2026). *Breaking the 3n² barrier for matrix multiplication over the binary field by elementary methods*. Version 2. Zenodo. [10.5281/zenodo.25792310](https://doi.org/10.5281/zenodo.25792310).
