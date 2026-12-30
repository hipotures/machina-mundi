import BinaryMM.Joint

/-! A single injective coefficient suffices for the baseline rank on E₂. -/
namespace BinaryMM.Koszul
open Matrix Module Finset
open scoped Classical
noncomputable section
variable {d n p a : ℕ}

theorem miss_avoid (T : Miss d p a) : a ∉ T.val :=
  fun mem => notMem_erase _ _ ((mem_powersetCard.mp T.property).1 mem)

def zeroExtend (E : Space n) (d p a : ℕ) :
    (Miss d p a → E) →ₗ[F₂] (Face d p → E) where
  toFun x S := if h : S.val ∈ ((range d).erase a).powersetCard p then x ⟨S.val,h⟩ else 0
  map_add' x y := by funext S; simp only [Pi.add_apply]; split <;> simp
  map_smul' c x := by funext S; simp only [Pi.smul_apply]; split <;> simp

theorem extended (E : Space n) (v : Miss d p a → E) (T : Miss d p a) :
    readFace (zeroExtend E d p a v) T.val = v T := by
  have mem : T.val ∈ (range d).powersetCard p := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp T.property
    exact mem_powersetCard.mpr ⟨sub.trans (erase_subset _ _),sz⟩
  rw [readFace, dite_eq_left mem]; change (if h : T.val ∈ ((range d).erase a).powersetCard p then v ⟨T.val,h⟩ else 0) = v T
  rw [dite_eq_left T.property]

theorem extended_zero (E : Space n) (v : Miss d p a → E) {S : Finset ℕ} (h : a ∈ S) :
    readFace (zeroExtend E d p a v) S = 0 := by
  have out : S ∉ ((range d).erase a).powersetCard p :=
    fun m => notMem_erase _ _ ((mem_powersetCard.mp m).1 h)
  unfold readFace; split
  · change (if h : S ∈ ((range d).erase a).powersetCard p then v ⟨S,h⟩ else 0) = 0
    rw [dite_eq_right out]
  · rfl

theorem pivot (E : Space n) (Z : Fin d → Mat F₂ n) (ha : a < d)
    (v : Miss d p a → E) (T : Miss d p a) :
    flatten p E Z (zeroExtend E d p a v) (fill ha T) =
      Z ⟨a,ha⟩ * (v T).val := by
  rw [flatten_apply]
  change ∑ i ∈ insert a T.val, pad Z i *
    (readFace (zeroExtend E d p a v) ((insert a T.val).erase i)).val = _
  rw [sum_insert (miss_avoid T),erase_insert (miss_avoid T),extended]
  have zero : ∑ i ∈ T.val, pad Z i *
      (readFace (zeroExtend E d p a v) ((insert a T.val).erase i)).val = 0 := by
    apply sum_eq_zero
    intro i hi
    have ne : a ≠ i := fun e => miss_avoid T (e.symm ▸ hi)
    rw [extended_zero E _ (mem_erase.mpr ⟨ne,mem_insert_self _ _⟩)]
    simp
  rw [zero,add_zero]
  simp [pad,ha]

theorem pivot_bound (E : Space n) (p : ℕ) (Z : Fin d → Mat F₂ n) (a : Fin d)
    (inj : Function.Injective (Z a).mulVecLin) :
    (d-1).choose p * finrank F₂ E ≤ flatRank p E Z := by
  have cancel (B C : Mat F₂ n) (e : Z a * B = Z a * C) : B = C := by
    ext i j
    have col : (Z a).mulVecLin (fun k => B k j) = (Z a).mulVecLin (fun k => C k j) :=
      congrArg (fun M : Mat F₂ n => fun k => M k j) e
    exact congrFun (inj col) i
  have hi : Function.Injective ((flatten p E Z).comp (zeroExtend E d p a.val)) := by
    intro v w h
    funext T
    have eq := congrFun h (fill a.isLt T)
    simp only [LinearMap.comp_apply, pivot] at eq
    exact Subtype.ext (cancel _ _ eq)
  have he := comp_right (zeroExtend E d p a.val) (flatten p E Z)
  rw [LinearMap.finrank_range_of_inj hi,finrank_pi_fintype] at he
  simpa only [sum_const,card_univ,miss_card a.isLt,smul_eq_mul] using he

end
end BinaryMM.Koszul
