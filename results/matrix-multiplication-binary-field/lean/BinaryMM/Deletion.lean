import BinaryMM.Annihilation

/-! A coordinate deletion on any family of forms. The number of
    deleted coordinates is exactly the rank on the chosen subspace.
    The correcting map takes its values in that same subspace. -/
namespace BinaryMM
open Matrix Module Compression Koszul
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}

structure Deletion (b : ι → Form n) (E : Space n) where
  mask : ι → Prop
  count : Fintype.card (Subtype mask) + finrank F₂ ↥(E ⊓ nulls b) = finrank F₂ E
  onto : Function.Surjective (fun X : E => fun j : Subtype mask => b j.val X.val)

namespace Deletion
variable {b : ι → Form n} {E : Space n}

theorem exists_deletion (b : ι → Form n) (E : Space n) : Nonempty (Deletion b E) := by
  let L := (LinearMap.pi b).domRestrict E
  let R := LinearMap.range L
  let t (j : ι) := (LinearMap.proj j : (ι → F₂) →ₗ[F₂] F₂).domRestrict R
  have sep : Function.Injective (LinearMap.pi t) := fun _ _ he => Subtype.ext he
  obtain ⟨κ,hκ,a,e,inj,eq⟩ := coordinates t sep
  let J := Set.range a
  let q : κ ≃ J := Equiv.ofInjective a inj
  refine ⟨⟨fun i => i ∈ J,?_,?_⟩⟩
  · have c : Fintype.card {i // i ∈ J} = finrank F₂ R := by
      rw [← Fintype.card_congr (show κ ≃ {i // i ∈ J} from q),e.finrank_eq,finrank_pi]
    have r := rank_restrict E (LinearMap.pi b)
    have h : R = E.map (LinearMap.pi b) := LinearMap.range_domRestrict _ _
    rw [← h,← c] at r
    have cardChange {A : Type} {i j : Fintype A} : @Fintype.card A i = @Fintype.card A j := by
      rw [Subsingleton.elim i j]
    exact (congrArg (fun m => m + finrank F₂ ↥(E ⊓ nulls b)) cardChange).trans r
  · intro y
    obtain ⟨v,hv⟩ := e.surjective (y ∘ q)
    obtain ⟨X,hX⟩ := v.property
    refine ⟨X,?_⟩
    funext j
    obtain ⟨i,rfl⟩ := q.surjective j
    have h := congrFun hv i
    rw [eq] at h
    change v.val (a i) = y (q i) at h
    rw [← hX] at h
    exact h

def pick (b : ι → Form n) (E : Space n) : Deletion b E :=
  Classical.choice (exists_deletion b E)

variable (d : Deletion b E)

abbrev kept := {j : ι // ¬ d.mask j}
abbrev removed := Subtype d.mask

theorem total : Fintype.card d.kept + Fintype.card d.removed = Fintype.card ι := by
  have h := Fintype.card_le_of_injective (fun j : d.removed => j.val) Subtype.val_injective
  unfold kept
  rw [Fintype.card_subtype_compl]
  exact Nat.sub_add_cancel h

theorem balance :
    Fintype.card d.kept + finrank F₂ E =
    Fintype.card ι + finrank F₂ ↥(E ⊓ nulls b) := by
  have e := d.total
  have r : Fintype.card d.removed + finrank F₂ ↥(E ⊓ nulls b) = finrank F₂ E := d.count
  omega

def read : Mat F₂ n →ₗ[F₂] (d.removed → F₂) := LinearMap.pi fun j => b j.val

theorem right : ∃ L : (d.removed → F₂) →ₗ[F₂] E,
    (d.read.domRestrict E).comp L = LinearMap.id :=
  (d.read.domRestrict E).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr d.onto)

def adjust : Mat F₂ n →ₗ[F₂] Mat F₂ n :=
  LinearMap.id - E.subtype.comp (d.right.choose.comp d.read)

theorem diff (X : Mat F₂ n) : X - d.adjust X ∈ E := by
  change X - (X - (d.right.choose (d.read X)).val) ∈ E
  rw [sub_sub_cancel]
  exact (d.right.choose (d.read X)).property

theorem gone (X : Mat F₂ n) (j : d.removed) : b j.val (d.adjust X) = 0 := by
  change b j.val (X - (d.right.choose (d.read X)).val) = 0
  rw [map_sub,sub_eq_zero]
  exact (congrFun (LinearMap.congr_fun d.right.choose_spec (d.read X)) j).symm

theorem keep_rank (a : ι → Form n) (h : ∀ X ∈ E, ∀ B, ∑ i, a i B * b i X = 0) :
    nulls (fun j : d.kept => a j.val) = nulls a := by
  ext B
  rw [mem_nulls,mem_nulls]
  constructor
  · intro hb i
    by_cases hi : d.mask i
    · let j : d.removed := ⟨i,hi⟩
      obtain ⟨X,hX⟩ := d.onto (Pi.single j 1)
      have e := h X X.property B
      rw [← Fintype.sum_subtype_add_sum_subtype d.mask] at e
      have off : ∑ k : d.kept, a k.val B * b k.val X.val = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hb k,zero_mul]
      rw [off,add_zero] at e
      have r (k : d.removed) : b k.val X.val = (Pi.single j 1 : d.removed → F₂) k := congrFun hX k
      change ∑ k : d.removed, a k.val B * b k.val X.val = 0 at e
      simpa only [r,Pi.single_apply,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true] using e
    · exact hb ⟨i,hi⟩
  · exact fun h j => h j.val

end Deletion
end
end BinaryMM
