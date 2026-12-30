import BinaryMM.Rectangle

/-! An alternative to choosing a dual basis in (5.3).
    At each step a single linear equation removes at least one
    dimension of the column support. At most n equations are needed. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι]

theorem nulls_cost (D : Space n) (c : ι → Form n) :
    finrank F₂ D ≤ Fintype.card ι + finrank F₂ ↥(D ⊓ nulls c) := by
  have e := rank_restrict D (LinearMap.pi c)
  have he := (D.map (LinearMap.pi c)).finrank_le
  rw [finrank_pi] at he
  exact e.symm.trans_le (Nat.add_le_add_right he _)

theorem one_cost (D : Space n) (c : Form n) :
    finrank F₂ D ≤ 1 + finrank F₂ ↥(D ⊓ LinearMap.ker c) := by
  have e := rank_restrict D c
  have he := (D.map c).finrank_le
  rw [finrank_self] at he
  exact e.symm.trans_le (Nat.add_le_add_right he _)

theorem prune (H D : Space n) (z : Terms n ι)
    (onto : Function.Surjective fun A : H => fun j => z.a j A.val)
    (eq : ∀ A ∈ H, ∀ X ∈ D, ∀ B, pairing n B (Aᵀ * X) = z.eval A B X) :
    ∃ E : Space n, E ≤ D ∧ finrank F₂ D ≤ finrank F₂ (colSpan D) + finrank F₂ E ∧
      ∀ A ∈ H, ∀ X ∈ E, Aᵀ * X = 0 := by
  by_cases hh : ∀ A ∈ H, ∀ X ∈ D, Aᵀ * X = 0
  · exact ⟨D,le_rfl,Nat.le_add_left _ _,hh⟩
  push Not at hh
  obtain ⟨A,ha,X,hx,ne⟩ := hh
  have h : ∃ j B, z.b j B * z.c j X ≠ 0 := by
    by_contra! h
    apply ne
    apply pair_zero
    intro B
    rw [eq A ha X hx B]
    exact Finset.sum_eq_zero fun j _ => by rw [mul_assoc,h,mul_zero]
  obtain ⟨j,B,hj⟩ := h
  obtain ⟨C,hC⟩ := onto (Pi.single j 1)
  have active (Y) (hy : Y ∈ D) (Z) : pairing n Z (C.valᵀ * Y) = z.b j Z * z.c j Y := by
    rw [eq _ C.property Y hy,Terms.eval]
    have e (i) : z.a i C.val = (Pi.single j 1 : ι → F₂) i := congrFun hC i
    simp only [e,Pi.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
  let D' := D ⊓ LinearMap.ker (z.c j)
  have sub : D' ≤ D := inf_le_left
  have step : colSpan D' < colSpan D := by
    refine lt_of_le_not_ge (Stable.cols_le fun _ h => col_mem (sub h)) ?_
    intro h
    have e : colSpan D' ≤ LinearMap.ker C.valᵀ.mulVecLin := by
      apply kills_col
      intro Y hy
      apply pair_zero
      intro Z
      rw [active Y hy.1 Z,show z.c j Y = 0 from hy.2,mul_zero]
    apply hj
    rw [← active X hx B,kill_mul (h.trans e) (col_mem hx),map_zero]
  have lt := Submodule.finrank_lt_finrank_of_lt step
  obtain ⟨E,hE,size,ok⟩ := prune H D' z onto (fun A ha X hx => eq A ha X (sub hx))
  refine ⟨E,hE.trans sub,?_,ok⟩
  have e : finrank F₂ D ≤ 1 + finrank F₂ D' := one_cost D (z.c j)
  omega
termination_by finrank F₂ (colSpan D)

end
end BinaryMM
