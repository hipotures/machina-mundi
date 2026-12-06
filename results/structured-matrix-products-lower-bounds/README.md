# Machine-checked tensor rank lower bounds for small structured matrix products

Paper: [`paper.pdf`](paper.pdf) ([TeX](paper.tex), [BibTeX](references.bib)).  
Full compressed ASCII LRAT proof archive (`27.139 GB`, `29` SHA-256-indexed payload files, groups **G1**–**G9**): Zenodo dataset [doi:10.5281/zenodo.24905754](https://doi.org/10.5281/zenodo.24905754).

**Category B** (computer-assisted, with a large **Category A** subset proved end-to-end inside the Lean 4.36.0 kernel without Mathlib).

> **Main Results.** Across all 19 structured $n \times n$ matrix multiplication families of Khoruzhii, Gelß and Pokutta (ISSAC 2026) for $n \in \{2, 3, 4\}$:
> - **$n = 2$:** all $19/19$ families are closed over $\mathbb{Z}$ and $\mathbb{Q}$, with all $19/19$ arbitrary-field lower bounds and $\operatorname{R}_K(\mathsf{ss}_2) = 5$ ($\operatorname{char} K \neq 2$) kernel-checked in Lean 4; SAT/LRAT (**G3**) certifies $\operatorname{R}_{\mathbb{Z}} = \operatorname{R}_{\mathbb{F}_2} = 6 > 5 = \operatorname{R}_{\mathbb{Q}}$ for $\mathsf{ss}_2, \mathsf{sw}_2, \mathsf{ww}_2$.
> - **$n = 3$:** $13/19$ families are closed over $\mathbb{Z}$ and $9/19$ over $\mathbb{Q}$, including Lean exact closures over every field of $\operatorname{char} K \neq 2$ for $\mathsf{kt}_3 = 6$, $\mathsf{kk}_3 = 9$, $\mathsf{uk}_3 = 10$, and $\mathsf{kg}_3 = 14$, plus the complete all-fields dichotomy $\operatorname{R}_K(\mathsf{kk}_3) = 8$ ($\operatorname{char} K = 2$) vs. $9$ ($\operatorname{char} K \neq 2$).
> - **$n = 4$:** $\operatorname{R}_K(\mathsf{uu}_4) = \operatorname{R}_K(\mathsf{ut}_4) = 19$ over every field, seven further families beat standalone Koszul bounds via peeling, and SAT/LRAT (**G9**) recovers $\operatorname{R}_{\mathbb{F}_2}(\mathsf{kt}_4) \ge 12$ where characteristic-$2$ degeneracy stalls peeling at $11$.
> - **Characteristic-$2$ separations:** necessary denominator $1/2$ ($\operatorname{R}_{\mathbb{Z}} = \operatorname{R}_{\mathbb{F}_2} > \operatorname{R}_{\mathbb{Q}}$) on $\mathsf{ss}_2/\mathsf{sw}_2/\mathsf{ww}_2$ ($6 > 5$), $\mathsf{uk}_3$ ($11 > 10$), and $\mathsf{st}_3$ ($11 > 10$).

## Trust boundary (Category A vs. Category B)

| Component | Checked by |
|---|---|
| Homomorphism monotonicity, zero-garbage corner peeling (all 6 mode pairs), flattenings, Koszul $\mathcal{K}_1$, trivial $d_0 d_1$ bound, orbit reductions, $\mathbb{F}_2$ CNF/cube-split soundness | Lean 4.36.0 kernel (`lean/StructuredMM/LowerBounds/{Algebra,Reductions,CNFSoundness}.lean`); axioms `propext`, `Classical.choice`, `Quot.sound` only; zero Mathlib, zero `native_decide` |
| All $19/19$ $n = 2$ arbitrary-field lower bounds, headline peeling closures and base-core reductions ($\mathsf{uu}_3, \mathsf{ut}_3, \mathsf{ul}_3, \mathsf{ug}_3, \mathsf{gt}_3, \mathsf{uu}_4, \mathsf{ut}_4$), exact $\operatorname{char} \neq 2$ closures ($\mathsf{ss}_2, \mathsf{kt}_3, \mathsf{kk}_3, \mathsf{uk}_3, \mathsf{kg}_3$), full all-fields $\mathsf{kk}_3$ dichotomy, and rational/finite-field witnesses | Lean 4.36.0 kernel (`lean/StructuredMM/LowerBounds/{StructuredTensors,Certificates}.lean`, `120` theorems in `lean/Audit.lean`, `37/37` tensors cross-checked bit-for-bit against `src/structured_tensors.py`) |
| Group **G1** (`27` algebraic/peeling certs), `46` serialized algebraic/Koszul/peeling submatrix-inverse certs (`data/algebraic_py_certificates.json`), and `6` frozen finite-field witnesses (`data/witnesses/`) | Pure Python 3 stdlib verifier [`src/verify_proof_bundle.py`](src/verify_proof_bundle.py) (`--only thm1_algebraic_peeling --verify-py-certs`, zero search, `< 1s`) |
| Groups **G2**–**G9** (`1,747` UNSAT leaves + cube-exhaustiveness refutations, `444,069,562` conflicts, `27.139 GB` compressed ASCII LRAT archive) | Independent deterministic CNF re-emission in `src/verify_proof_bundle.py` + C verifier `lrat-check` (built from pinned `marijnheule/drat-trim` commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`) |

## Contents

- [`paper.pdf`](paper.pdf), [`paper.tex`](paper.tex), [`references.bib`](references.bib) — 15-page preprint.
- [`data/`](data/) (`2.28 MB`, `19` files) — Git-ready mirror containing `bundle_manifest.json`, `algebraic_py_certificates.json` (`46` serialized certificates), all 9 proof specifications (`specs/thm1..thm9.json`), all `6` frozen finite-field witnesses (`witnesses/*.json`), `SHA256SUMS`, and `ZENODO_SHA256SUMS`.
- [`src/`](src/) — pure-stdlib verifier (`verify_proof_bundle.py`), tensor/peeling/SAT libraries (`structured_tensors.py`, `peeling.py`, `sat_tensor_rank.py`), certificate generators (`generate_lean_certificates.py`, `export_py_certificates.py`), and audit harnesses (`audit_lean.py`, `audit_paper.py`).

## Reproduce

### 1. Lean 4.36.0 kernel verification

```bash
cd lean && lake build StructuredMM.LowerBounds && cd ..
python3 scripts/check_forbidden.py
python3 scripts/check_axioms.py
python3 results/structured-matrix-products-lower-bounds/src/audit_lean.py
```

### 2. Mode A — Offline Git-only check (`< 1s`, zero network)

Verifies `data/SHA256SUMS`, all `6` witnesses in `data/witnesses/`, all `27` algebraic/peeling certificates in **G1**, and all `46` serialized submatrix-inverse certificates in `data/algebraic_py_certificates.json`:

```bash
python3 results/structured-matrix-products-lower-bounds/src/verify_proof_bundle.py \
  --bundle results/structured-matrix-products-lower-bounds/data \
  --only thm1_algebraic_peeling --verify-py-certs --workers 2
```

### 3. Mode B — Fast **G4** LRAT smoke test (`~0.8s` replay, `17.2 MB` archive)

Download `thm4_kt3_and_kk3__proofs.tar` (SHA-256 `8bc4d2006b2d5f2f6c01da51b84274d6bc49f99f7ab1cf8c13518212ab4132eb`) from Zenodo record `10.5281/zenodo.24905754`, build `lrat-check` from `marijnheule/drat-trim` (`2e3b2dc0ecf938addbd779d42877b6ed69d9a985`), and replay **G4**:

```bash
git clone https://github.com/marijnheule/drat-trim.git /tmp/drat-trim
git -C /tmp/drat-trim checkout 2e3b2dc0ecf938addbd779d42877b6ed69d9a985
make -C /tmp/drat-trim lrat-check

mkdir -p /tmp/g4_bundle/theorems/thm4_kt3_and_kk3
cp results/structured-matrix-products-lower-bounds/data/ZENODO_SHA256SUMS /tmp/g4_bundle/SHA256SUMS
cp results/structured-matrix-products-lower-bounds/data/bundle_manifest.json /tmp/g4_bundle/
cp -r results/structured-matrix-products-lower-bounds/data/witnesses /tmp/g4_bundle/
cp results/structured-matrix-products-lower-bounds/data/specs/thm4_kt3_and_kk3.json /tmp/g4_bundle/theorems/thm4_kt3_and_kk3/spec.json
curl -fsSL https://zenodo.org/api/records/24905754/files/thm4_kt3_and_kk3__proofs.tar/content \
  -o /tmp/g4_bundle/theorems/thm4_kt3_and_kk3/proofs.tar

python3 results/structured-matrix-products-lower-bounds/src/verify_proof_bundle.py \
  --bundle /tmp/g4_bundle --only thm4_kt3_and_kk3 --workers 2 \
  --lrat-check /tmp/drat-trim/lrat-check
```

### 4. Full Zenodo LRAT archive replay (`27.14 GB`, ~2 minutes on 16 cores)

Download all files from [doi:10.5281/zenodo.24905754](https://doi.org/10.5281/zenodo.24905754), restore the directory paths using `ZENODO_FILENAME_MAP.json`, and run:

```bash
python3 results/structured-matrix-products-lower-bounds/src/verify_proof_bundle.py \
  --bundle /path/to/zenodo_bundle --workers 16 --lrat-check /path/to/lrat-check
```

## License and attribution

All original code, Lean 4 proofs, data, and manuscript files are released into the public domain under **CC0 1.0**. Published upper-bound schemes used for comparison and dyadic rational verification originate from [khoruzhii/flip-cpd](https://github.com/khoruzhii/flip-cpd) (commit `9eeb17f4`, **MIT license**); all derived files incorporating schemes from `flip-cpd` (including `lean/StructuredMM/LowerBounds/Certificates.lean` and `src/generate_lean_certificates.py`) retain their MIT license notice alongside the CC0 1.0 release.
