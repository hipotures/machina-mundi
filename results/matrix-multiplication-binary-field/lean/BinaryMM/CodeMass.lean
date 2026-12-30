import BinaryMM.Increment
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A coding proof of the averaging step of Lemma 4. At each step split
    the mass equally between all vectors and the span of good vectors.
    At a leaf distribute the remaining mass uniformly on its matrix space. -/
namespace BinaryMM.Compression
open Matrix Module Finset
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ}

theorem jensen {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → ℝ) :
    (2:ℝ)^(𝔼 i, g i) ≤ 𝔼 i, (2:ℝ)^g i := by
  let a := Real.log 2 * 𝔼 i, g i
  have aux (i : ι) : (Real.log 2 * g i - a) + 1 ≤ (2:ℝ)^g i / Real.exp a := by
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_sub]
    exact Real.add_one_le_exp _
  have e := expect_le_expect (s:=univ) (fun i _ => aux i)
  rw [expect_add_distrib,expect_sub_distrib,← mul_expect,Fintype.expect_const,
    Fintype.expect_const,← expect_div] at e
  change a - a + 1 ≤ _ at e
  rw [sub_self,zero_add,le_div_iff₀ (Real.exp_pos _),one_mul] at e
  rw [Real.rpow_def_of_pos (by norm_num)]
  exact e

variable {V : Type} [AddCommGroup V] [Module F₂ V] [Fintype V]

def uniform (U : Submodule F₂ V) (x : V) : ℝ :=
  if x ∈ U then (2:ℝ)^(-(finrank F₂ U : ℝ)) else 0

omit [Fintype V] in
theorem uniform_nn (U : Submodule F₂ V) (x : V) : 0 ≤ uniform U x := by
  unfold uniform
  split <;> positivity

theorem uniform_mass (U : Submodule F₂ V) : ∑ x, uniform U x = 1 := by
  unfold uniform
  rw [← sum_filter,sum_const,nsmul_eq_mul,← Fintype.card_subtype,
    show Fintype.card {x // x ∈ U} = 2^finrank F₂ U from binary_card U,
    Real.rpow_neg (by norm_num),Real.rpow_natCast]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

theorem submass (U : Submodule F₂ V) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x : U, f x.val ≤ ∑ x : V, f x := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => x ∈ U)]
  exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => hf _))

/-- If each outcome on U has mass at least 2^g, then the total mass
    accounts for both the mean exponent and the dimension of U. -/
theorem exponent (U : Submodule F₂ V) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x)
    (g : U → ℝ) (hg : ∀ x : U, (2:ℝ)^g x ≤ f x.val) :
    (2:ℝ)^((finrank F₂ U:ℝ) + 𝔼 x, g x) ≤ ∑ x, f x := by
  apply le_trans _ (submass U f hf)
  rw [Real.rpow_add (by norm_num),Real.rpow_natCast]
  have e := (jensen g).trans (expect_le_expect (fun i _ => hg i))
  rw [expect_eq_sum_div_card _ (fun x : U => f x.val),card_univ,binary_card] at e
  push_cast at e
  rw [le_div_iff₀ (by positivity),mul_comm] at e
  exact e

def chance (m : ℕ) (U : Space n) (W : Plane n) (x : Vec n) : ℝ :=
  (uniform (good U W m) x + uniform ⊤ x)/2

theorem chance_nn (m : ℕ) (U : Space n) (W : Plane n) (x : Vec n) :
    0 ≤ chance m U W x := div_nonneg (add_nonneg (uniform_nn _ _) (uniform_nn _ _)) (by norm_num)

theorem chance_mass (m : ℕ) (U : Space n) (W : Plane n) :
    ∑ x, chance m U W x = 1 := by
  unfold chance
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,sum_add_distrib,uniform_mass,uniform_mass]
  norm_num

theorem chance_bound {C : ℝ} {m : ℕ} (hC : 0 ≤ C) (h : n ≤ C*m)
    (U : Space n) (W : Plane n) (x : Vec n) :
    (2:ℝ)^(-(finrank F₂ (good U W m):ℝ) - C * inc U W x - 1) ≤ chance m U W x := by
  rw [Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  by_cases hx : inc U W x ≤ m
  · have mem : x ∈ good U W m := Submodule.subset_span hx
    refine le_trans ?_ (le_add_of_nonneg_right (uniform_nn _ _))
    rw [uniform,ite_eq_left mem]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (sub_le_self _ (mul_nonneg hC (by positivity)))
  · refine le_trans ?_ (le_add_of_nonneg_left (uniform_nn _ _))
    rw [uniform,ite_eq_left Submodule.mem_top,finrank_top,finrank_pi,Fintype.card_fin]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have e := h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge hx)) hC)
    linarith [Nat.cast_nonneg (α:=ℝ) (finrank F₂ (good U W m))]

def mass (m : ℕ) : ℕ → Space n → Plane n → Mat F₂ n → ℝ
  | 0, U, _, B => uniform U B
  | l+1, U, W, B => ∑ x, chance m U W x * mass m l (step U x) (reach U x) B

theorem mass_nn (m l : ℕ) (U : Space n) (W : Plane n) (B : Mat F₂ n) :
    0 ≤ mass m l U W B := by
  induction l generalizing U W with
  | zero => exact uniform_nn U B
  | succ l ih =>
    rw [mass]
    exact sum_nonneg fun x _ => mul_nonneg (chance_nn _ _ _ _) (ih _ _)

theorem total (m l : ℕ) (U : Space n) (W : Plane n) :
    ∑ B, mass m l U W B = 1 := by
  induction l generalizing U W with
  | zero => exact uniform_mass U
  | succ l ih =>
    simp_rw [mass]
    rw [sum_comm]
    simp_rw [← mul_sum,ih,mul_one]
    exact chance_mass _ _ _

end
end BinaryMM.Compression
