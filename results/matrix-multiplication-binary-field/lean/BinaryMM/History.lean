import BinaryMM.CodeMass

/-! The finite averaging estimate for Lemma 4, with independent choices of
    the number of steps and the maximum cost of a good vector. -/
namespace BinaryMM.Compression
open Matrix Module Finset
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ}

def score (C a : ℝ) (l : ℕ) (U : Space n) (W : Plane n) (B : Mat F₂ n) : ℝ :=
  -(finrank F₂ U:ℝ) + l*(a - B.rank - 1) - finrank F₂ W - C*credit U W B

def penalty (C : ℝ) (m : ℕ) (U : Space n) (W : Plane n) (x : Vec n) : ℝ :=
  -(finrank F₂ (good U W m):ℝ) - C * inc U W x - 1

theorem score_step {C a : ℝ} {m : ℕ} (hC : 0 ≤ C) (l : ℕ) (U : Space n)
    (W : Plane n) (B : Mat F₂ n)
    (bad : (finrank F₂ (good U W m):ℝ) + a ≤ (finrank F₂ W:ℝ) + n) :
    score C a (l+1) U W B ≤ (finrank F₂ (Null B):ℝ) +
      𝔼 x : Null B, (penalty C m U W x.val +
        score C a l (step U x.val) (reach U x.val) B) := by
  have eq (x : Vec n) :
      penalty C m U W x + score C a l (step U x) (reach U x) B =
      (-(finrank F₂ (good U W m):ℝ) - 1 - finrank F₂ U + l*(a - B.rank - 1)) -
        C*((inc U W x:ℝ) + credit (step U x) (reach U x) B) := by
    have e : (finrank F₂ (reach U x):ℝ) + finrank F₂ (step U x) = finrank F₂ U := by
      exact_mod_cast step_dim U x
    unfold score penalty
    linarith
  simp_rw [eq]
  rw [expect_sub_distrib,Fintype.expect_const,← mul_expect,expect_add_distrib]
  have drop : (𝔼 x : Null B, (inc U W x.val:ℝ)) +
        (𝔼 x : Null B, credit (step U x.val) (reach U x.val) B) ≤ credit U W B := by
    unfold credit
    rw [expect_add_distrib, add_comm]
    exact add_le_add_left (credit_step U B) _
  have dim : (B.rank:ℝ) + finrank F₂ (Null B) = n := by
    have h := B.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_pi,Fintype.card_fin] at h
    exact_mod_cast h
  unfold score
  push_cast
  linarith only [mul_le_mul_of_nonneg_left drop hC,dim,bad]

/-- Every space obtained by adding at most l vector constraints has
    codimension at most l*n. We use this larger class of spaces here. -/
def Bad (m l : ℕ) (a : ℝ) (T : Space n) : Prop :=
  ∀ (U : Space n) (W : Plane n), U ≤ T → finrank F₂ T ≤ finrank F₂ U + l*n →
    (finrank F₂ (good U W m):ℝ) + a ≤ (finrank F₂ W:ℝ) + n

theorem mass_lower {C a : ℝ} {m : ℕ} (hC : 0 ≤ C) (h : n ≤ C*m)
    (l : ℕ) (U : Space n) (W : Plane n) (B : Mat F₂ n) (member : B ∈ U)
    (bad : Bad m l a U) : (2:ℝ)^score C a l U W B ≤ mass m l U W B := by
  induction l generalizing U W with
  | zero =>
    rw [mass,uniform,ite_eq_left member]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    simp only [score,Nat.cast_zero,zero_mul,add_zero]
    linarith [Nat.cast_nonneg (α:=ℝ) (finrank F₂ W),mul_nonneg hC (credit_nn U W B)]
  | succ l ih =>
    rw [mass]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (score_step hC l U W B (bad U W le_rfl (Nat.le_add_right _ _)))) ?_
    apply exponent (Null B) _ (fun x => mul_nonneg (chance_nn _ _ _ _) (mass_nn _ _ _ _ _))
    intro x
    have sub : Bad m l a (step U x.val) := by
      intro A Z hs hd
      apply bad A Z (hs.trans inf_le_left)
      have dim := step_dim U x.val
      have lim := dim_plane (reach U x.val)
      rw [Nat.succ_mul]
      omega
    have mem : B ∈ step U x.val := ⟨member,x.property⟩
    rw [Real.rpow_add (by norm_num)]
    exact mul_le_mul (chance_bound hC h U W x.val) (ih _ _ mem sub) (by positivity)
      (chance_nn _ _ _ _)

theorem history (T : Space n) {C a : ℝ} {m l : ℕ} (hC : 0 ≤ C) (h : n ≤ C*m)
    (err : (n:ℝ) + C*n < l*(a - meanRank T - 1)) :
    ∃ (U : Space n) (W : Plane n), U ≤ T ∧ finrank F₂ T ≤ finrank F₂ U + l*n ∧
      (finrank F₂ W:ℝ) + n < (finrank F₂ (good U W m):ℝ) + a := by
  by_contra! hbad
  have bad : Bad m l a T := hbad
  let g : T → ℝ := fun B =>
    -(finrank F₂ T:ℝ) + l*(a - B.val.rank - 1) - n - C*n
  have low (B : T) : (2:ℝ)^g B ≤ mass m l T ⊤ B.val := by
    refine le_trans ?_ (mass_lower hC h l T ⊤ B.val B.property bad)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    simp only [g,score,finrank_top,finrank_pi,Fintype.card_fin]
    linarith only [mul_le_mul_of_nonneg_left (credit_top T B.val) hC]
  have e := exponent T _ (mass_nn m l T ⊤) g low
  rw [total] at e
  have pos : 0 < (finrank F₂ T:ℝ) + 𝔼 B, g B := by
    unfold g
    simp only [expect_sub_distrib,expect_add_distrib,← mul_expect,Fintype.expect_const]
    unfold meanRank at err
    linarith only [err]
  have impossible := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) pos
  rw [Real.rpow_zero] at impossible
  exact impossible.not_ge e

end
end BinaryMM.Compression
