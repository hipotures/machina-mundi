import BinaryMM.Schedule

/-! A choice of a stable subspace and both strips, before taking limits.
    The penalty tends to infinity and all four normalized differences
    are at most 8 divided by the penalty for sufficiently large n. -/
namespace BinaryMM.Stable
open Module Matrix Finset Compression Filter Topology
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ}

structure Regular (T : Space n) where
  G : Space n
  W : Plane n
  V : Plane n
  sub : G ≤ T
  col : W ≤ colSpan G
  row : V ≤ rowSpan G
  strips : G ≤ columns W ⊔ rows V
  cost : penalty n*((finrank F₂ T:ℝ) - finrank F₂ G) ≤ 4*(n:ℝ)^2
  opt : Optimal (penalty n) G W V

def clean (T : Space n) : Regular T := Classical.choice (by
  obtain ⟨G,W,V,hG,hW,hV,inc,sz,opt⟩ := choose_space T (penalty n)
  exact ⟨⟨G,W,V,hG,hW,hV,inc,sz,opt⟩⟩)

namespace Regular
variable {T : Space n} (a : Regular T)

theorem weight_gap (hn : 1 ≤ n) (hp : 1 ≤ penalty n) :
    0 ≤ (finrank F₂ a.W:ℝ) + finrank F₂ a.V - meanRank a.G ∧
    penalty n*((finrank F₂ a.W:ℝ) + finrank F₂ a.V - meanRank a.G) ≤ 8*n := by
  refine ⟨sub_nonneg.mpr (mean_strips a.strips),?_⟩
  have e := narrow (penalty_nn n) a.opt hn
  have f : 1 + penalty n ≤ 2*penalty n := by linarith
  linarith only [mul_le_mul_of_nonneg_left e (penalty_nn n),
    mul_le_mul_of_nonneg_right f (mul_nonneg (penalty_nn n)
      (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))), penalty_power n]

private theorem clear_gap {x : ℝ} (hn : 1 ≤ n) (hp : 1 ≤ penalty n) (h : 0 ≤ x)
    (e : (n:ℝ)*x*size n ≤ penalty n*(n:ℝ)^2) : penalty n*x ≤ 8*n := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have cp : 0 < penalty n := by linarith
  have he := (mul_le_mul_of_nonneg_left (penalty_size n) (mul_nonneg pos.le h)).trans e
  apply le_of_mul_le_mul_left _ (mul_pos pos cp)
  linarith only [he,show 0 ≤ penalty n*(n:ℝ)^2 by positivity]

theorem column_gap (hn : 1 ≤ n) (hp : 1 ≤ penalty n) :
    0 ≤ (finrank F₂ (colSpan a.G):ℝ) - sampleWidth (size n) a.G ∧
    penalty n*((finrank F₂ (colSpan a.G):ℝ) - sampleWidth (size n) a.G) ≤ 8*n := by
  have aux : sampleWidth (size n) a.G ≤ finrank F₂ (colSpan a.G) := by
    refine (expect_le_expect (g:=fun _ => (finrank F₂ (colSpan a.G):ℝ)) ?_).trans_eq
      (Fintype.expect_const _)
    intro z _
    exact Nat.cast_le.mpr (Submodule.finrank_mono (iSup_le fun i =>
      le_iSup (fun A : a.G => LinearMap.range A.val.mulVecLin) (z i)))
  exact ⟨sub_nonneg.mpr aux,clear_gap hn hp (sub_nonneg.mpr aux)
    (col_gap (penalty_nn n) a.opt a.strips (size n))⟩

theorem rows_gap (hn : 1 ≤ n) (hp : 1 ≤ penalty n) :
    0 ≤ (finrank F₂ (rowSpan a.G):ℝ) - sampleRows (size n) a.G ∧
    penalty n*((finrank F₂ (rowSpan a.G):ℝ) - sampleRows (size n) a.G) ≤ 8*n := by
  have aux : sampleRows (size n) a.G ≤ finrank F₂ (rowSpan a.G) := by
    refine (expect_le_expect (g:=fun _ => (finrank F₂ (rowSpan a.G):ℝ)) ?_).trans_eq
      (Fintype.expect_const _)
    intro z _
    exact Nat.cast_le.mpr (Submodule.finrank_mono (iSup_le fun i =>
      le_iSup (fun A : a.G => LinearMap.range A.valᵀ.mulVecLin) (z i)))
  exact ⟨sub_nonneg.mpr aux,clear_gap hn hp (sub_nonneg.mpr aux)
    (row_gap (penalty_nn n) a.opt a.strips (size n))⟩

end Regular
end
end BinaryMM.Stable
