import BinaryMM.Sampling
import Mathlib.Analysis.Real.Sqrt

/-! The weight bound of Section 2 for arbitrary restricted formulas. -/
namespace BinaryMM
open Matrix Module Finset
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ}

abbrev Space (n : ℕ) := Submodule F₂ (Mat F₂ n)

def meanRank (E : Space n) : ℝ := 𝔼 B : E, ((B.val.rank):ℝ)

theorem meanRank_bounds (E : Space n) : 0 ≤ meanRank E ∧ meanRank E ≤ n := by
  constructor
  · exact expect_nonneg fun _ _ => Nat.cast_nonneg _
  · refine (expect_le_expect (g := fun _ => (n:ℝ)) ?_).trans_eq (Fintype.expect_const _)
    intro B _
    exact_mod_cast (show B.val.rank ≤ n by simpa using rank_le_card_width B.val)

/-- A list of products computing the restriction to M × E. Keeping the
    index type arbitrary allows deletion of terms without renumbering. -/
structure Restricted (E : Space n) (ι : Type) [Fintype ι] where
  left : ι → Form n
  right : ι → E →ₗ[F₂] F₂
  out : ι → Mat F₂ n
  correct : ∀ A (B : E), A * B.val = ∑ i, (left i A * right i B) • out i

namespace Restricted
variable {E : Space n} {ι : Type} [Fintype ι] (g : Restricted E ι)

theorem separates : Function.Injective (LinearMap.pi g.right) := by
  intro B B' h
  apply Subtype.ext
  rw [← one_mul B.val,← one_mul B'.val,g.correct,g.correct]
  exact sum_congr rfl fun i _ => by rw [show g.right i B = g.right i B' from congrFun h i]

theorem rank_weight (B : E) : n * B.val.rank ≤ weight g.right B := by
  let J := {i : ι // g.right i B ≠ 0}
  let emit : (J → F₂) →ₗ[F₂] Mat F₂ n :=
    ∑ i : J, (LinearMap.proj i).smulRight (g.out i.val)
  have incl : LinearMap.range (LinearMap.mulRight F₂ B.val) ≤ LinearMap.range emit := by
    rintro _ ⟨A,rfl⟩
    refine ⟨fun i => g.left i.val A * g.right i.val B, ?_⟩
    change _ = A * B.val
    rw [g.correct,← Fintype.sum_subtype_add_sum_subtype (fun i => g.right i B ≠ 0)]
    have zero : ∑ i : {i : ι // ¬ g.right i B ≠ 0},
        (g.left i.val A * g.right i.val B) • g.out i.val = 0 := by
      exact sum_eq_zero fun i _ => by simp [not_not.mp i.property]
    rw [zero,add_zero]
    unfold emit
    rw [LinearMap.sum_apply]
    rfl
  have le := (Submodule.finrank_mono incl).trans (LinearMap.finrank_range_le _)
  rw [rank_mulRight, finrank_pi] at le
  exact le.trans_eq (Fintype.card_subtype _)

include g in
theorem sample_bound (j : ℕ) :
    2*n*((2:ℝ)^j-1)*meanRank E + 2^j * (finrank F₂ E:ℝ) ≤
      2^j * (Fintype.card ι + (2:ℝ)^j*n) := by
  let J := Fin j
  let L : (J → F₂) → (J → E) →ₗ[F₂] Mat F₂ n :=
    fun α => E.subtype.comp (combo α)
  obtain ⟨v,hv⟩ := good_sample J (fun B : E => (B.val.rank:ℝ)) (by positivity)
  change ((2:ℝ)^Fintype.card J - 1) * meanRank E ≤ ∑ α, ((L α v).rank:ℝ) at hv
  obtain ⟨w,hw,sp⟩ := sparse_tuple g.right g.separates (m:=fun _ => n) L v
  have small : (activeOn g.right w).card + finrank F₂ E ≤ Fintype.card ι + 2^j * n := by
    apply le_trans sp
    apply Nat.add_le_add_left
    apply le_trans (b:=∑ _α : J → F₂, n)
    · exact sum_le_sum fun α _ => by simpa using rank_le_card_width (L α v)
    · simp [J,ZMod.card]
  have estimate : 2*n*(∑ α, (L α v).rank) ≤ 2^j * (activeOn g.right w).card := by
    have le : n*(∑ α, (L α v).rank) ≤ ∑ α, weight g.right (combo α w) := by
      rw [mul_sum]
      exact sum_le_sum fun α _ => (Nat.mul_le_mul_left n (hw α)).trans
        (g.rank_weight (combo α w))
    rw [mul_assoc]
    simpa [J] using (Nat.mul_le_mul_left 2 le).trans_eq (activity g.right w)
  have joint : 2*n*(∑ α, (L α v).rank) + 2^j * finrank F₂ E ≤
      2^j * (Fintype.card ι + 2^j * n) :=
    (Nat.add_le_add_right estimate _).trans (by rw [← mul_add]; exact Nat.mul_le_mul_left _ small)
  rw [show Fintype.card J = j from Fintype.card_fin _] at hv
  rw [mul_assoc (2*(n:ℝ))]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*(n:ℝ))) _).trans ?_
  exact_mod_cast joint

/- Lemma 3. The error 4 n √n is uniform in E and the formula. -/
include g in
theorem weight_bound :
    (finrank F₂ E:ℝ) + 2*n*meanRank E - 4*n*Real.sqrt n ≤ Fintype.card ι := by
  by_cases hn : n = 0
  · have le := E.finrank_le
    simp [hn,finrank_matrix] at le
    rw [le]; simp [hn]
  have sq : 1 ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  obtain ⟨j,hq,hl⟩ := exists_nat_pow_near sq (show (1:ℝ) < 2 by norm_num)
  let Q : ℝ := 2^(j+1)
  have hQ : 0 < Q := by positivity
  have up : Q ≤ 2 * Real.sqrt n := by
    rw [show Q = 2*2^j by unfold Q; ring]
    exact mul_le_mul_of_nonneg_left hq (by norm_num)
  have le : meanRank E ≤ Q * Real.sqrt n := calc
    _ ≤ (n:ℝ) := (meanRank_bounds E).2
    _ = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hl.le (by positivity)
  have e : 2*n*(Q-1)*meanRank E + Q * finrank F₂ E ≤
      Q * (Fintype.card ι + Q*n) := g.sample_bound (j+1)
  apply le_of_mul_le_mul_left _ hQ
  linarith only [e,mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ Q*n),
    mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ (n:ℝ))]

end Restricted
end
end BinaryMM
