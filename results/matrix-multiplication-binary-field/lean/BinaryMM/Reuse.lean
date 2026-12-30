import BinaryMM.Prune

/-! Recover information on the opposite kernel from any set of
    deleted output terms. All lengths and dimensions here are finite. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

variable {n : ℕ} {ι σ : Type} [Fintype ι] [Fintype σ] {U : Space n}

namespace Terms
variable (z : Terms n ι) (d : Deletion z.c U)

def after := nulls (fun i : d.kept => z.a i.val)
def lost : Terms n d.removed where
  a j := z.a j.val
  b j := z.b j.val
  c j := z.c j.val

def piv := Deletion.pick (z.lost d).a (z.after d)
abbrev surplus := (z.piv d).kept
abbrev pivotSet := (z.piv d).removed

def paid : Terms n (z.pivotSet d) where
  a j := z.a j.val.val
  b j := z.b j.val.val
  c j := z.c j.val.val

def reduce (D : Space n) := D ⊓ nulls (fun j : z.surplus d => z.c j.val.val)

def recovered : Terms n (d.kept ⊕ z.pivotSet d) where
  a := Sum.elim (fun j => z.a j.val) (z.paid d).a
  b := Sum.elim (fun j => z.b j.val) (z.paid d).b
  c := Sum.elim (fun j => z.c j.val) (z.paid d).c

theorem lost_eq : z.after d ⊓ nulls (z.lost d).a = nulls z.a := by
  ext A
  constructor
  · intro h
    apply mem_nulls.mpr
    intro i
    by_cases hi : d.mask i
    · exact mem_nulls.mp h.2 ⟨i,hi⟩
    · exact mem_nulls.mp h.1 ⟨i,hi⟩
  · exact fun h => ⟨mem_nulls.mpr fun i => mem_nulls.mp h i.val,
      mem_nulls.mpr fun i => mem_nulls.mp h i.val⟩

theorem surplus_count : Fintype.card (z.surplus d) + finrank F₂ (z.after d) =
    Fintype.card d.removed + finrank F₂ (nulls z.a) := by
  rw [← z.lost_eq d]
  exact (z.piv d).balance

theorem recovered_count : Fintype.card (d.kept ⊕ z.pivotSet d) +
    Fintype.card (z.surplus d) = Fintype.card ι := by
  rw [Fintype.card_sum,add_assoc,add_comm (Fintype.card (z.pivotSet d)),
    (z.piv d).total,d.total]

theorem recovered_null : nulls (z.recovered d).a = nulls z.a := by
  ext A
  constructor
  · intro h
    have ha : A ∈ z.after d := mem_nulls.mpr fun j => mem_nulls.mp h (.inl j)
    rw [← z.lost_eq d]
    exact ⟨ha,(z.piv d).detected A ha fun j => mem_nulls.mp h (.inr j)⟩
  · intro h
    apply mem_nulls.mpr
    rintro (j|j)
    · exact mem_nulls.mp h j.val
    · exact mem_nulls.mp h j.val.val

theorem recover_eval {D : Space n} {X : Mat F₂ n} (hx : X ∈ z.reduce d D) (A B) :
    z.eval A B X = (z.recovered d).eval A B X := by
  unfold eval
  rw [← Fintype.sum_subtype_add_sum_subtype d.mask,
    ← Fintype.sum_subtype_add_sum_subtype (z.piv d).mask,Fintype.sum_sum_type]
  have zero : ∑ j : z.surplus d, z.a j.val.val A * z.b j.val.val B * z.c j.val.val X = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [show z.c j.val.val X = 0 from mem_nulls.mp hx.2 j,mul_zero]
  rw [zero,add_zero,add_comm]
  rfl

theorem recover_paid {A : Mat F₂ n} (ha : A ∈ z.after d) (B X) :
    (z.recovered d).eval A B X = (z.paid d).eval A B X := by
  unfold eval
  rw [Fintype.sum_sum_type]
  have zero : ∑ j : d.kept, z.a j.val A * z.b j.val B * z.c j.val X = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [show z.a j.val A = 0 from mem_nulls.mp ha j,zero_mul,zero_mul]
  exact (congrArg (· + (z.paid d).eval A B X) zero).trans (zero_add _)

end Terms

namespace Parts
variable (f : Parts n ι σ) (d : Deletion f.I.c U) {D : Space n}

theorem recovered_valid (hd : D ≤ f.swap.raw) :
    (f.I.recovered d).swap.Valid (f.I.reduce d D) := by
  intro A X B hx
  rw [f.swap.cut A X B (hd hx.1)]
  change f.I.swap.eval A X B = _
  rw [Terms.swap_eval,Terms.swap_eval,f.I.recover_eval d hx]

theorem prune_recovered (hd : D ≤ f.swap.raw) :
    ∃ E : Space n, E ≤ f.I.reduce d D ∧
      finrank F₂ D ≤ Fintype.card (f.I.surplus d) + n + finrank F₂ E ∧
      f.I.after d ≤ columns (perp (colSpan E)) := by
  have eq : ∀ A ∈ f.I.after d, ∀ X ∈ f.I.reduce d D, ∀ B,
      pairing n B (Aᵀ * X) = (f.I.paid d).eval A B X := by
    intro A ha X hx B
    rw [f.recovered_valid d hd Aᵀ X B hx,Terms.swap_eval,transpose_transpose,
      f.I.recover_paid d ha]
  obtain ⟨E,he,hsize,hvan⟩ := prune _ _ _ (f.I.piv d).onto eq
  refine ⟨E,he,?_,?_⟩
  · have H : finrank F₂ D ≤ Fintype.card (f.I.surplus d) + finrank F₂ (f.I.reduce d D) :=
      nulls_cost D _
    have := dim_plane (colSpan (f.I.reduce d D))
    omega
  · intro A ha
    have e : Aᵀ ∈ rows (perp (colSpan E)) := rows_perp.mpr fun _ h => kills_col (hvan A ha) h
    change Aᵀᵀ ∈ columns _ at e
    rwa [transpose_transpose] at e

end Parts
end
end BinaryMM
