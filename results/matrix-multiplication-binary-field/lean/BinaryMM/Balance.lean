import BinaryMM.Multiplicity
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Section 4. A finite second-moment argument for a balanced low-rank slice. -/
namespace BinaryMM
open Matrix
open scoped BigOperators

variable {n r j : ℕ}

noncomputable def sign (a : F₂) : ℝ := if a = 0 then 1 else -1

theorem binary_cases (a : F₂) : a = 0 ∨ a = 1 := by revert a; decide

theorem sign_add (a b : F₂) : sign (a+b) = sign a * sign b := by
  have two : (1:F₂) + 1 = 0 := by decide
  rcases binary_cases a with rfl|rfl <;> rcases binary_cases b with rfl|rfl <;> simp [sign,two]

abbrev Pair (n : ℕ) := (Fin n → F₂) × (Fin n → F₂)
def outer (v : Pair n) := vecMulVec v.1 v.2
def sample (z : Fin j → Pair n) : Mat F₂ n := ∑ i, outer (z i)

theorem sample_rank (z : Fin j → Pair n) : (sample z).rank ≤ j := by
  induction j with
  | zero => simp [sample]
  | succ j ih =>
    let A := outer (z 0)
    let B := sample (fun i : Fin j => z i.succ)
    have e : sample z = A+B := Fin.sum_univ_succ _
    have add : (A+B).rank ≤ A.rank+B.rank := by
      unfold Matrix.rank
      rw [mulVecLin_add]
      exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
        (Submodule.finrank_add_le_finrank_add_finrank _ _)
    rw [e]
    have hA : A.rank ≤ 1 := rank_vecMulVec_le _ _
    have hB : B.rank ≤ j := ih _
    omega

private theorem four_signs (a b c : F₂) :
    |sign a + sign (a+b) + sign (a+c) + sign ((a+b)+(c+1))| ≤ 2 := by
  have two : (1:F₂) + 1 = 0 := by decide
  rcases binary_cases a with rfl|rfl <;> rcases binary_cases b with rfl|rfl <;>
    rcases binary_cases c with rfl|rfl <;> simp only [two,add_zero,zero_add] <;> norm_num [sign]

/-- Translating the two inputs separately by a pair of unit vectors
    gives four signs of product -1. This suffices without the exact bias. -/
theorem one_bias (α : Form n) (ne : α ≠ 0) :
    |𝔼 v : Pair n, sign (α (outer v))| ≤ 1/2 := by
  obtain ⟨i,j,e⟩ := form_unit ne
  let a : Fin n → F₂ := Pi.single i 1
  let b : Fin n → F₂ := Pi.single j 1
  have one : α (vecMulVec a b) = 1 := by
    have eq : vecMulVec a b = single i j 1 := by
      ext k l
      by_cases h : i=k <;> by_cases g : j=l <;>
        simp [a,b,vecMulVec,Pi.single_apply,h,g,eq_comm]
    exact eq ▸ e
  let f := fun v : Pair n => sign (α (outer v))
  let F := fun v : Pair n => f v + f (v+(a,0)) + f (v+(0,b)) + f (v+(a,b))
  have small : ∀ v, |F v| ≤ 2 := by
    rintro ⟨x,y⟩
    simpa only [F,f,outer,Prod.fst_add,Prod.snd_add,add_zero,add_vecMulVec,vecMulVec_add,
      map_add,one] using four_signs (α (vecMulVec x y)) (α (vecMulVec a y)) (α (vecMulVec x b))
  have avg (v : Pair n) : (𝔼 w, f (w+v)) = 𝔼 w, f w :=
    Fintype.expect_equiv (Equiv.addRight v) _ _ (by intros; rfl)
  have bound : |𝔼 v, F v| ≤ 2 := by
    apply (Finset.abs_expect_le _ _).trans
    exact (Finset.expect_le_expect (s:=Finset.univ) (g:=fun _ => (2:ℝ))
      (fun v _ => small v)).trans_eq (Fintype.expect_const _)
  unfold F at bound
  simp only [Finset.expect_add_distrib,avg] at bound
  change |𝔼 v, f v| ≤ 1/2
  rw [abs_le] at bound ⊢
  constructor <;> linarith

theorem sample_bias (α : Form n) (ne : α ≠ 0) (j : ℕ) :
    |𝔼 z : Fin j → Pair n, sign (α (sample z))| ≤ (1/2)^j := by
  induction j with
  | zero => simp [sample,sign]
  | succ j ih =>
    let e : (Pair n × (Fin j → Pair n)) ≃ (Fin (j+1) → Pair n) :=
      Fin.consEquiv (fun _ => Pair n)
    have prod : (𝔼 z : Fin (j+1) → Pair n, sign (α (sample z))) =
        (𝔼 v, sign (α (outer v))) * 𝔼 z : Fin j → Pair n, sign (α (sample z)) := by
      rw [← Fintype.expect_equiv e (fun x => sign (α (sample (e x)))) _ (by intros; rfl)]
      rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_mul]
      apply Finset.expect_congr rfl
      intro v _
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro z _
      have h : sample (e (v,z)) = outer v + sample z := by
        unfold sample
        rw [Fin.sum_univ_succ]
        simp [e,Fin.consEquiv]
      rw [h,map_add,sign_add]
    rw [prod,abs_mul,pow_succ']
    exact mul_le_mul (one_bias α ne) ih (abs_nonneg _) (by norm_num)

noncomputable def bias (f : Formula F₂ n r) (A : Mat F₂ n) : ℝ :=
  ∑ i, sign (f.left i A)

theorem bias_card (f : Formula F₂ n r) (A : Mat F₂ n) :
    bias f A = (r:ℝ) - 2*Fintype.card (f.Active A) := by
  have eq (x : F₂) : sign x = 1 - 2*(if x ≠ 0 then 1 else 0 : ℝ) := by
    rcases binary_cases x with rfl|rfl <;> norm_num [sign]
  unfold bias Formula.Active
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole,Fintype.card_subtype]
  simp

open scoped Classical in
theorem Formula.secondMoment (f : Formula F₂ n r) (least : r = BinaryMM.rank F₂ n)
    (j : ℕ) : (𝔼 z : Fin j → Pair n, (bias f (sample z))^2) ≤
      (r:ℝ)*n+(r:ℝ)^2*(1/2)^j := by
  have prod (A : Mat F₂ n) :
      (bias f A)^2 = ∑ i, ∑ k, sign ((f.left i + f.left k) A) := by
    simp only [bias,sq,Finset.sum_mul,Finset.mul_sum,LinearMap.add_apply,sign_add]
    exact Finset.sum_comm
  have term (i k : Fin r) :
      (𝔼 z : Fin j → Pair n, sign ((f.left i + f.left k) (sample z))) ≤
        (if f.left k = f.left i then 1 else 0 : ℝ) + (1/2)^j := by
    split
    · have h : ∀ a, sign a ≤ 1 := fun a => by unfold sign; split <;> norm_num
      apply le_trans (b:=(1:ℝ))
      · exact (Finset.expect_le_expect (g:=fun _ => (1:ℝ)) (fun _ _ => h _)).trans_eq
          (Fintype.expect_const _)
      · exact le_add_of_nonneg_right (by positivity)
    · rename_i h
      have ne : f.left i + f.left k ≠ 0 := by
        intro he
        apply h
        ext A
        have hx := LinearMap.congr_fun he A
        change f.left i A + f.left k A = 0 at hx
        exact (show ∀ x y : F₂, x+y = 0 → y=x by decide) _ _ hx
      rw [zero_add]
      exact (le_abs_self _).trans (sample_bias _ ne j)
  simp_rw [prod, Finset.expect_sum_comm]
  apply le_trans (b:=∑ _ : Fin r, ((n:ℝ)+r*(1/2)^j))
  · apply Finset.sum_le_sum
    intro i _
    apply le_trans (Finset.sum_le_sum (fun k _ => term i k))
    rw [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply add_le_add_left
    have e := f.multiplicity least (f.left i)
    rw [Fintype.card_subtype] at e
    exact_mod_cast e
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)

/-- Explicit form of the balanced-slice argument, valid for every j and n. -/
theorem Formula.balanced (f : Formula F₂ n r) (least : r = BinaryMM.rank F₂ n)
    (j : ℕ) : ∃ A : Mat F₂ n, A.rank ≤ j ∧
      ((r:ℝ)-2*Fintype.card (f.Active A))^2 ≤ (r:ℝ)*n+(r:ℝ)^2*(1/2)^j := by
  obtain ⟨z,_,e⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty (f.secondMoment least j)
  rw [bias_card] at e
  exact ⟨sample z,sample_rank _,e⟩

end BinaryMM
