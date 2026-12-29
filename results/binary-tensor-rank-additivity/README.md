# Additivity of tensor rank over the binary field through rank nine

Andrzej Marszałek · Independent Researcher · [ORCID](https://orcid.org/0009-0006-6148-2965)

29 December 2026 · [Preprint v1 on Zenodo](https://doi.org/10.5281/zenodo.25759585) · [Machina Mundi](https://github.com/hipotures/machina-mundi)

The theorem concerns ordinary rank of three-way tensors over the two-element field. The rank of a direct sum is additive if one summand has rank at most eight or both summands have rank at most nine. In particular two rank-nine summands always require eighteen terms. The pair of ranks nine and ten is outside the theorem.

## Verification

In this result folder or the extracted Zenodo archive, run the following commands before rebuilding the PDF.

```sh
sha256sum --check SHA256SUMS.txt
python3 -IB verify.py
```

The checksum list in the source ZIP covers the archive contents. The Git copy also includes the PDF and its checksum. Rebuilding the PDF can change its digest.

The computation runs offline with Python 3.10 or later (standard library) and GNU g++ with C++17 and OpenMP. It creates two temporary executables. The temporary directory must allow execution. The C++ programs request up to twelve threads. Set `OMP_THREAD_LIMIT` to a smaller value if needed. The last line should read `All computations passed. See the paper for the proof.`

The driver compares all seven programs with their respective text outputs. The expected files are regression checks. The proof uses the actual finite computations and the arguments in the paper. No SAT solver, GPU, stored rank labels or third-party Python packages are needed.

| Program | What it checks |
| --- | --- |
| `burnside.py` | Counts 394,776 nonzero orbits from the group action alone. |
| `distinct.cpp` | Separates all input rows using invariants. Each stage refines the ties left by the preceding stage. |
| `cover.py` | Reconstructs every input tensor, checks the small-format upper bounds, enumerates the dimension inequalities and checks the list of 556 length-nine rows. |
| `support.py` | Computes slice ranks by elimination, checks the four properties of Proposition 3.1 and the minima of Section 6. The extra enumeration on three-dimensional subcodes checks the multiplicity argument of Section 4. |
| `profiles.py` | Recomputes the slice ranks by counting images of binary matrices. Its table also contains the length-nine decompositions. |
| `lengths.cpp` | Uses coverage and 19,861,875 additions of simple tensors to check the exact ranks as in Section 7.4. This strengthens the upper-bound checks used in the main theorem. |
| `triangular.py` | Checks the example in Section 8 on 216 coefficients and all 63 nonzero output functionals. |

`binary.py` contains shared elementary operations. The two C++ programs share the invariant code in `distinct.cpp`.

## Short check for a reviewer

Copy just `profiles.py` into any directory and run

```sh
python3 -IB profiles.py --embedded-only
```

This checks the 556 formulas and 25,020 slices, including the eight rows treated in Section 5 and the minimum of 24 over the remaining 548 rows. It assumes the supplied selection of rows. Use the full check to certify completeness and exact tensor ranks. Without the flag the script also checks a neighboring `rank9.csv` if present.

## Data and attribution

Kirill Khoruzhii, Patrick Gelß and Sebastian Pokutta, [*3×3×3 and 4×4×4 Tensor Orbits over Finite Fields*](https://doi.org/10.5281/zenodo.23725762), version 1.1, Zenodo, 2026. The two original files `t4f2_tensors.npy` and `t4f2_decompositions.npy` are unchanged. The tables in `rank9.csv` and `profiles.py` select the 556 rows with nine nonzero terms, preserve the zero-based indices and re-encode tensors and factors as hexadecimal digits. The CSV also records computed slice ranks. The original arrays and the adapted data are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The 64-bit tensor mask has bit `16*i+4*j+k` at coordinate `(i,j,k)`. A factor is a four-bit vector with coordinate zero in the low bit. Each group of three consecutive factors gives one term. The supplied arrays use an 80-byte header. The verification code reads the payload directly.

The example in Section 8 reduces the numerical identity `st-333-rank11-rec-0-2-1-z.txt` modulo two. It originates in the [flip graph work of Khoruzhii, Gelß and Pokutta](https://doi.org/10.1145/3815436.3815455) and is also used in [*Tensor rank of structured matrix products with and without division by two*](https://doi.org/10.5281/zenodo.25737575). The paper gives the bit convention for that example.

## Manuscript

Build the PDF with `tectonic paper.tex`. Tectonic may need to fetch TeX resources on the first run. A local cache allows an offline build with `tectonic -C paper.tex`. The bibliography is part of the TeX source. The release build used Tectonic 0.17.0, Python 3.14.4 and GNU g++ 15.2.0.

The manuscript includes the author's disclosure of AI assistance. Bibliographic metadata checks followed the citation-management workflow in [Kassis et al., *Scientific Agent Skills*](https://arxiv.org/abs/2609.00065).

The accompanying CC0 dedication in `LICENSE` applies to the author's original contributions. Third-party material retains its own terms as described above.

## Citation

Andrzej Marszałek, *Additivity of tensor rank over the binary field through rank nine*, Zenodo, version 1 (2026), [10.5281/zenodo.25759585](https://doi.org/10.5281/zenodo.25759585).
