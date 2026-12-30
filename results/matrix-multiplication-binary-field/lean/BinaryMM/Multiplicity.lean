import BinaryMM.Slice

/-! Section 4. A repeated first form can be removed at the cost of one row. -/
namespace BinaryMM
open Matrix
variable {n r : ℕ}

abbrev Form (n : ℕ) := Mat F₂ n →ₗ[F₂] F₂

theorem form_unit {α : Form n} (ne : α ≠ 0) :
    ∃ i j : Fin n, α (single i j 1) = 1 := by
  by_contra! h
  apply ne
  ext A
  induction A using Matrix.induction_on' with
  | h_zero => simp
  | h_add A B ha hb => simpa [map_add] using congrArg₂ (· + ·) ha hb
  | h_std_basis i j x =>
    have cases2 : ∀ a : F₂, a = 0 ∨ a = 1 := by decide
    rcases cases2 x with rfl|rfl
    · simp
    · exact (cases2 _).resolve_right (h i j)

theorem family_upper {ι : Type} [Fintype ι] (a b : ι → Form n) (c : ι → Mat F₂ n)
    (ok : ∀ A B, A*B = ∑ i, (a i A * b i B) • c i) :
    rank F₂ n ≤ Fintype.card ι := by
  let e := (Fintype.equivFin ι).symm
  let f : Formula F₂ n (Fintype.card ι) :=
    ⟨a ∘ e,b ∘ e,c ∘ e,fun A B => (ok A B).trans (Equiv.sum_comp e
      (fun i => (a i A * b i B) • c i)).symm⟩
  exact f.upper

open scoped Classical in
theorem Formula.multiplicity (f : Formula F₂ n r) (least : r = BinaryMM.rank F₂ n)
    (α : Form n) :
    Fintype.card {i // f.left i = α} ≤ n := by
  classical
  by_cases hn : n = 0
  · subst n
    have le : BinaryMM.rank F₂ 0 ≤ 0 := by
      let g : Formula F₂ 0 0 := ⟨0,0,0,fun _ _ => Subsingleton.elim _ _⟩
      exact g.upper
    have r0 : r = 0 := by omega
    clear least
    subst r
    simp
  have pos : 0 < n := Nat.pos_of_ne_zero hn
  obtain ⟨p,q,hpq⟩ : ∃ p q : Fin n, α = 0 ∨ α (single p q 1) = 1 := by
    by_cases h : α = 0
    · exact ⟨⟨0,pos⟩,⟨0,pos⟩,.inl h⟩
    obtain ⟨i,j,e⟩ := form_unit h
    exact ⟨i,j,.inr e⟩
  let C : Mat F₂ n := single p q 1
  let cut : Mat F₂ n →ₗ[F₂] Mat F₂ n := LinearMap.id - α.smulRight C
  have cut0 (A : Mat F₂ n) : α (cut A) = 0 := by
    change α (A - α A • C) = 0
    rcases hpq with h|h
    · rw [h]; rfl
    · simp only [map_sub,map_smul,C,h,smul_eq_mul,mul_one,sub_self]
  let J := {i : Fin r // ¬ f.left i = α}
  let a : J ⊕ Fin n → Form n := Sum.elim (fun i => (f.left i.val).comp cut) (fun _ => α)
  let b : J ⊕ Fin n → Form n := Sum.elim (fun i => f.right i.val)
    (fun j => entryLinearMap F₂ F₂ q j)
  let c : J ⊕ Fin n → Mat F₂ n := Sum.elim (fun i => f.out i.val)
    (fun j => single p j 1)
  have shorter : BinaryMM.rank F₂ n ≤ Fintype.card (J ⊕ Fin n) := by
    apply family_upper a b c
    intro A B
    rw [Fintype.sum_sum_type]
    have first := f.correct (cut A) B
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => f.left i = α)] at first
    have z : ∑ i : {i // f.left i = α},
        (f.left i.val (cut A) * f.right i.val B) • f.out i.val = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [i.property,cut0]
    rw [z,zero_add] at first
    have row : ∑ j : Fin n, (α A * B q j) • (single p j 1 : Mat F₂ n) =
        (α A • C) * B := by
      rw [smul_mul_assoc]
      ext i j
      by_cases h : i=p
      · subst i; simp [C,Matrix.sum_apply,Matrix.single_apply,single_mul_apply_same]
      · simp [C,Matrix.sum_apply,Ne.symm h,single_mul_apply_of_ne _ _ _ _ _ h]
    change A*B = (∑ i : J, (f.left i.val (cut A)*f.right i.val B) • f.out i.val) +
      ∑ j : Fin n, (α A * B q j) • (single p j 1 : Mat F₂ n)
    rw [← first,row,← add_mul]
    change A*B = (A - α A • C + α A • C)*B
    rw [sub_add_cancel]
  rw [Fintype.card_sum,Fintype.card_fin] at shorter
  unfold J at shorter
  rw [Fintype.card_subtype_compl,Fintype.card_fin] at shorter
  have le : Fintype.card {i // f.left i = α} ≤ r := by
    simpa using Fintype.card_le_of_injective (fun i : {i // f.left i = α} => i.val)
      Subtype.val_injective
  omega

end BinaryMM
