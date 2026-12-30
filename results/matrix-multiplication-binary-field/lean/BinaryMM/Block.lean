import BinaryMM.Formula

/-! The Hankel block in the exterior power estimate, over the binary field.
Here p is the input degree k-1. Coordinates are indexed by subsets.
Removing the smallest index reduces first the degree and then the number
of columns. This avoids extending the field for Vandermonde evaluation. -/
namespace BinaryMM.Koszul
open Finset

def Equations (p l a : ℕ) (w : ℕ → Finset ℕ → F₂) : Prop :=
  ∀ i ≤ p, ∀ S ⊆ Ico a (a+p+l), S.card = p+1 →
    ∑ j ∈ range l, (if a+i+j ∈ S then w j (S.erase (a+i+j)) else 0) = 0

/-- All input coordinates of a kernel vector vanish. No lower bound on
    either parameter is needed. -/
theorem block (p l a : ℕ) (w : ℕ → Finset ℕ → F₂) (h : Equations p l a w) :
    ∀ j < l, ∀ S ⊆ Ico a (a+p+l), S.card = p → w j S = 0 := by
  have has (j : ℕ) (hj : j < l) (S : Finset ℕ) (hs : S ⊆ Ico a (a+p+l))
      (hc : S.card = p) (ha : a ∈ S) : w j S = 0 := by
    have hp : 0 < p := hc ▸ card_pos.mpr ⟨a,ha⟩
    let u := fun i T => w i (insert a T)
    have hu : Equations (p-1) l (a+1) u := by
      intro i hi T ht ct
      have out : a ∉ T := fun ha => by have := mem_Ico.mp (ht ha); omega
      have sub : insert a T ⊆ Ico a (a+p+l) := by
        intro b hb
        rcases mem_insert.mp hb with rfl|hb
        · rw [mem_Ico]; omega
        · have := mem_Ico.mp (ht hb); rw [mem_Ico]; omega
      have e := h (i+1) (by omega) _ sub (by rw [card_insert_of_notMem out]; omega)
      refine Eq.trans (sum_congr rfl ?_) e
      intro k _
      have ne : a ≠ a+(i+1)+k := by omega
      simp only [show a+1+i+k = a+(i+1)+k by omega,mem_insert,Ne.symm ne,
        false_or,erase_insert_of_ne ne,u]
    have sub : S.erase a ⊆ Ico (a+1) (a+1+(p-1)+l) := by
      intro b hb
      obtain ⟨ne,mem⟩ := mem_erase.mp hb
      have := mem_Ico.mp (hs mem)
      rw [mem_Ico]; omega
    have ez := block (p-1) l (a+1) u hu j hj _ sub (by rw [card_erase_of_mem ha,hc])
    simpa only [u,insert_erase ha] using ez
  intro j hj S hs hc
  by_cases ha : a ∈ S
  · exact has j hj S hs hc ha
  have first (T : Finset ℕ) (ht : T ⊆ Ico a (a+p+l)) (ct : T.card = p) :
      w 0 T = 0 := by
    by_cases mem : a ∈ T
    · exact has _ (by omega) T ht ct mem
    have sub : insert a T ⊆ Ico a (a+p+l) := insert_subset (mem_Ico.mpr (by omega)) ht
    have e := h 0 (Nat.zero_le _) _ sub (by rw [card_insert_of_notMem mem,ct])
    rw [sum_eq_single 0] at e
    · simpa [mem] using e
    · intro k hk ne
      split
      · rename_i hmem
        apply has k (mem_range.mp hk) _ ((erase_subset _ _).trans sub)
        · rw [card_erase_of_mem hmem,card_insert_of_notMem mem,ct]; omega
        · exact mem_erase.mpr ⟨by omega,mem_insert_self _ _⟩
      · rfl
    · simp [show 0 < l by omega]
  by_cases hj0 : j = 0
  · exact hj0 ▸ first S hs hc
  let v := fun i => w (i+1)
  have hv : Equations p (l-1) (a+1) v := by
    intro i hi T ht ct
    have sub : T ⊆ Ico a (a+p+l) := by
      intro b hb; have := mem_Ico.mp (ht hb); rw [mem_Ico]; omega
    have e := h i hi T sub ct
    have z : (if a+i+0 ∈ T then w 0 (T.erase (a+i+0)) else 0) = 0 := by
      split
      · rename_i mem
        exact first _ ((erase_subset _ _).trans sub) (by rw [card_erase_of_mem mem,ct]; omega)
      · rfl
    conv at e =>
      lhs
      arg 1
      rw [show l = l-1+1 by omega]
    rw [sum_range_succ',z,add_zero] at e
    refine Eq.trans (sum_congr rfl ?_) e
    intro k _
    simp only [v,show a+1+i+k = a+i+(k+1) by omega]
  have sub : S ⊆ Ico (a+1) (a+1+p+(l-1)) := by
    intro b hb
    have := mem_Ico.mp (hs hb)
    have ne : b ≠ a := by rintro rfl; contradiction
    rw [mem_Ico]; omega
  have e := block p (l-1) (a+1) v hv (j-1) (by omega) S sub hc
  simpa only [v,show j-1+1=j by omega] using e
termination_by p+l

end BinaryMM.Koszul
