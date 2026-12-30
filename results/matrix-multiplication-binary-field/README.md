# Breaking the 3n² barrier for matrix multiplication over the binary field by elementary methods

**Andrzej Marszałek** · Independent Researcher · [ORCID](https://orcid.org/0009-0006-6148-2965)

[Preprint v1, 30 December 2026](https://zenodo.org/records/25776718) ·
[DOI 10.5281/zenodo.25776718](https://doi.org/10.5281/zenodo.25776718) ·
[PDF](https://zenodo.org/records/25776718/files/matrix-multiplication-binary-field.pdf) · [Source ZIP](https://zenodo.org/records/25776718/files/matrix-multiplication-binary-field-source.zip) ·
[LaTeX](paper.tex) · [Certificate](certificate-v4.py) · [Reference output](results.txt)

Let rₙ be the smallest number of products of linear forms needed to
multiply two arbitrary n × n matrices over 𝔽₂. Theorem 1 proves
**lim inf rₙ/n² > 3.112** as n tends to infinity. Corollary 2 extends
this bound to the integers and to any commutative ring with identity
that admits a unital surjection onto 𝔽₂. The proof gives no explicit
starting order for the asymptotic inequality.

## Reading the proof

* Sections 2–6 use matrix spaces of small average rank, exterior powers
  and a low-rank slice of a shortest formula to prove a strict gap
  above three without computation.
* Sections 7–8 derive further necessary inequalities. The exact finite
  cover in Section 8 is part of the proof of the coefficient 3.112.
* Section 9 treats one symmetric branch of the scalar inequalities.
  The threshold on that branch gives no additional lower bound on
  bilinear rank. The optimum over all branches remains open.

## Verification

Run the following commands in this directory with Python 3.10 or later.
The checker uses only the standard library. Leave assertions enabled.

~~~sh
python3 -IB certificate-v4.py
~~~

The script covers closed boxes with outward rounding in integer arithmetic.
It visits 64,617 outer nodes, performs 359,237 inner tests and records
127,317 exclusions in the completed cover. It also checks two rational
signs for Section 9. The file name preserves the identifier of the checker
used during review. These computations assume the mathematical reduction
in the paper. They do not constitute a formal verification of the proof.

To compare the complete output and check file integrity with standard
Unix tools and GNU coreutils, run

~~~sh
sha256sum --check SHA256SUMS.txt
python3 -IB certificate-v4.py > reproduced.txt
diff -u results.txt reproduced.txt
~~~

## Typesetting and license

Run <code>tectonic paper.tex</code> with the TeX bundle available.
The bibliography is included in the source. The Python check requires
no TeX installation. The source ZIP omits the separately supplied PDF.
The checksum manifest in the ZIP covers the source files. The repository
manifest also covers the PDF.

The author dedicates the paper, certificate and reference output to the
public domain under [CC0 1.0](LICENSE).

## Citation

Andrzej Marszałek (2026). *Breaking the 3n² barrier for matrix multiplication over the binary field by elementary methods*. Version 1. Zenodo. [10.5281/zenodo.25776718](https://doi.org/10.5281/zenodo.25776718).
