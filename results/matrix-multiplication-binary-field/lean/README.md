# Binary matrix multiplication in Lean 4

[Theorem 1 and Corollary 2](BinaryMM/Main.lean) of
[the paper](../paper.tex) are formalized in Lean 4.36.0. The entry point
`BinaryMM.binary_liminf` proves that the lower limit of ordinary binary
bilinear rank divided by n² is strictly greater than **389/125 = 3.112**.
It takes no hypotheses.

```lean
theorem binary_liminf :
    ENNReal.ofReal ((389 : ℝ) / 125) <
      liminf (fun n : ℕ => ENNReal.ofReal ((rank (ZMod 2) n : ℝ) / (n : ℝ)^2)) atTop
```

The extended nonnegative reals allow the lower limit to be infinite.
The result gives no explicit starting size. `rank_eq_trilinear` relates
the least length to (1.1) for every n and r. `integer_bound` proves
the claim over ℤ. `ring_bound` only requires a unital map to the binary
field. [Qualitative.lean](BinaryMM/Qualitative.lean) proves the strict
gap above three separately without using the generated cover.

The proof follows Sections 1–8 with some alternative arguments detailed
below. The separate symmetric optimization in Section 9 is outside this
formalization. The project accompanies [version 2](https://doi.org/10.5281/zenodo.25792310)
by Andrzej Marszałek. The paper describes the formalization on pages 12–13.

## What has been checked

* `Formula` defines bilinear formulas, their coefficient equations and least
  length. It proves the area lower bound and transport along a ring map.
* `Asymptotic` proves that the binary target implies the integer target.
* `Slice` proves a finite rank inequality for a slice of a binary formula.
  `Multiplicity`, `Balance` and `Sequence` give a sequence of actual low-rank
  slices and equation (4.1) under the negation of the target.
* `Sparse`, `Minors`, `Coordinates` and `Sampling` prove simultaneous rank
  preservation and count active forms over binary sums, with multiplicity.
  [Weight.lean](BinaryMM/Weight.lean) proves Lemma 3 for arbitrary subspaces.
* [Whole.lean](BinaryMM/Whole.lean) proves the unconditional bounds
  `finite_three` and `lower_three`. The finite bound is
  rₙ ≥ 3n² − 2n − 4n√n. The lower limit is at least 3. This step uses
  the mean rank of all binary matrices, bounded below by n − 1.
* [Supports.lean](BinaryMM/Supports.lean) proves Lemma 4 as `compression`.
  It returns both strips inside the new supports. Their total width is at
  most μ(T) + 4n^(2/3) and the loss of dimension is at most 4n^(5/3).
  `Increment` proves the two-sample inequality. `CodeMass` and `History`
  replace the entropy chain rule by a recursive probability calculation.
  [Compression.lean](BinaryMM/Compression.lean) accounts for the linear
  conditions on a basis of good vectors.
* [ExteriorLimit.lean](BinaryMM/ExteriorLimit.lean) proves Lemma 5 as
  `Koszul.both` and `Koszul.single` for sequences of actual restrictions.
  [Block.lean](BinaryMM/Block.lean) proves the Hankel block has zero kernel
  by induction on the exterior degree and number of columns. The two
  simultaneous tests use a shared quotient and an extended injection.
  [JointFinite.lean](BinaryMM/JointFinite.lean) gives explicit bounds.
  The proof fixes the block size first, rounds the limiting width up and
  then lets the block size grow. It includes the case of zero width.
* [Stability.lean](BinaryMM/Stability.lean) proves Lemma 6. The proof
  minimizes a weighted sum of the actual support and strip dimensions
  and the codimension. [TupleMass.lean](BinaryMM/TupleMass.lean) encodes
  the common column span by one projection matrix. For d samples, the
  expected codimension of the restriction to that span is at most n²/d.
  The row estimate uses the same minimizer. We take d = ⌊log₂ ⌊√n⌋⌋
  so that d grows and 2^d ≤ √n for n ≥ 1.
* [SectionFour.lean](BinaryMM/SectionFour.lean) starts from failure of
  `Target F₂` and constructs actual binary formulas satisfying the first
  six fields of `Limits`. [Parts.lean](BinaryMM/Parts.lean) identifies
  the two orientations using the transpose pairing. [Cut.lean](BinaryMM/Cut.lean)
  preserves the first-list rank when removing coordinates. The limiting
  procedure in [Route.lean](BinaryMM/Route.lean) uses one ultrafilter
  refining the filter of the realizing sequence. `Series.Y_cut` gives (5.1).
* [ExactRanks.lean](BinaryMM/ExactRanks.lean) gives exact first and last
  list ranks after shortening. [ReuseLimit.lean](BinaryMM/ReuseLimit.lean)
  proves (5.3) for every restriction. The finite argument in
  [Prune.lean](BinaryMM/Prune.lean) adds one equation at a time, decreasing
  the dimension of the column support at each step. This costs at most n.
* [Capacity.lean](BinaryMM/Capacity.lean) supplies both projections and
  (6.3). [Either.lean](BinaryMM/Either.lean) proves (6.4) in both
  orientations with the actual column width of the kernel as a witness.
  [Direct.lean](BinaryMM/Direct.lean) derives (7.1) given x ≤ r.
* [TupleCut.lean](BinaryMM/TupleCut.lean) performs a common deletion
  for all binary sums of a tuple. The correction lands in the row strip.
  [TupleTest.lean](BinaryMM/TupleTest.lean) encodes the joint image by
  one square matrix. [UpperWidths.lean](BinaryMM/UpperWidths.lean)
  proves both upper bounds (6.5).
* [KernelCut.lean](BinaryMM/KernelCut.lean) preserves rank by testing a
  separate binary matrix for each deleted coordinate.
  [KernelLimit.lean](BinaryMM/KernelLimit.lean) gives (7.2) and (7.3).
  [KernelWeight.lean](BinaryMM/KernelWeight.lean) completes Lemma 8.
* [Reduction.lean](BinaryMM/Reduction.lean) constructs every field of
  `Limits` from the negation of the bound, using the same two orientations
  and the same ultrafilter throughout.
* [System.lean](BinaryMM/System.lean) lists the real inequalities used from
  Sections 4–7 in the paper's units. The theorem `Limits.coefficient` in
  [Finite.lean](BinaryMM/Finite.lean) proves that they force
  `389/125 < R` when `k = R/2 - 1`.

The finite argument covers the whole real box. `Height` proves the starting
bounds and the two quadratic cutoffs. `Rounding`, `Strips`, `Geometry`,
`Fresh`, `Projection`, `Dual`, `Coupling` and `Local` verify the interval
tests and their composition. `Coverage` accounts for real points between
grid values and for the shared endpoints of the child intervals.

## Reproduction

Run these commands from this directory with elan installed. Lean 4.36.0
and the dependencies are pinned by [lean-toolchain](lean-toolchain),
[lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json).
For a new installation, fetch the Mathlib build cache with `lake exe cache get`.

~~~sh
export LEAN_NUM_THREADS=2
lake build BinaryMM
lake env lean Audit.lean > Audit.actual
diff -u expected/Audit.txt Audit.actual
lake build BinaryMM.Main
lake env lean FiniteAudit.lean > FiniteAudit.actual
diff -u expected/FiniteAudit.txt FiniteAudit.actual
~~~

The first target includes the separate proof of the strict gap above
three. The second target builds the quantitative proof. Compare the
reports with [Audit.txt](expected/Audit.txt) and
[FiniteAudit.txt](expected/FiniteAudit.txt). The latter includes the
full type of `BinaryMM.binary_liminf`.

## Regenerating the cover

The 104 files in [BinaryMM/Generated](BinaryMM/Generated/) are included.
To regenerate them, keep [certificate-v4.py](../certificate-v4.py) in
the parent directory and run the following with Python 3.10 or later.

~~~sh
python3 -IB scripts/make_cover.py
(cd .. && sha256sum --quiet --check SHA256SUMS.txt)
~~~

The generator chooses a split plan. It writes 103 modules of subtree
proofs and one module that combines them. Each of the 7,349 reductions
uses `decide +kernel`. Lean computes both children of each of the 7,348
joins from the parent box. The theorem `BinaryMM.Check.covered` has type
`BinaryMM.Check.Covered BinaryMM.Check.start` and uses no axioms.
The main theorem depends only on `propext`, `Classical.choice` and
`Quot.sound`.

## Clean build record

On 30 December 2026, Lake built all 189 project modules from source in
an empty project build directory. The two audit files account for the
remaining two Lean sources. Both outputs matched the references byte
for byte. Of the 120 distinct declarations audited, the cover theorem
used no axioms and the other 119 used the three standard axioms above.

The build used Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
and cached dependencies including Mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All 191 Lean files,
the Lake configuration, the dependency manifest, the generator and the
Python checker in this release match the inputs of that build.

The verification took about 20 minutes on Linux. An initial run reached
a thread allocation limit. The successful run set `LEAN_NUM_THREADS=2`
for Lake and passed `-j1 -s32768 -DElab.async=false` to Lean through
a local launcher. These flags control worker threads, stack size and
asynchronous elaboration. In a similarly constrained environment, the
same flags can be set for project modules by adding the following line
after the top-level `defaultTargets` entry in a working copy of
`lakefile.toml`, after checking the original files.

~~~toml
weakLeanArgs = ["-j1", "-s32768", "-DElab.async=false"]
~~~

For the two audits in that environment, pass the flags directly after
`lake env lean`. The build emitted suggestions to use the newer module
syntax when importing Mathlib. Both build targets and both audits
exited successfully.
