import BinaryMM.TupleCut

/-! Represent the joint image by one square matrix. Its linear
    test is chosen at the reference tuple and then held fixed. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

open Finset Stable
variable {n d : ℕ} {ι : Type} [Fintype ι] {E : Space n}

def concatenate (v : Fin d → E) : (Fin d → Vec n) →ₗ[F₂] Vec n :=
  ∑ j, (v j).val.mulVecLin.comp (LinearMap.proj j)

theorem concat_apply (v : Fin d → E) (x) :
    concatenate v x = ∑ j, (v j).val.mulVecLin (x j) := by
  simp [concatenate,LinearMap.sum_apply]

theorem concat_image (v : Fin d → E) :
    LinearMap.range (concatenate v) = images v := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [concat_apply]
    apply Submodule.sum_mem
    intro i _
    exact (le_iSup (fun j => LinearMap.range (v j).val.mulVecLin) i)
      (LinearMap.mem_range_self _ _)
  · apply iSup_le
    intro i
    rintro _ ⟨x,rfl⟩
    refine ⟨Pi.single i x,?_⟩
    rw [concat_apply,sum_eq_single i]
    · simp
    · intro j _ h; simp [Pi.single_eq_of_ne h]
    · simp

theorem sample_test (v : Fin d → E) :
    ∃ L : (Fin d → E) →ₗ[F₂] Mat F₂ n, (L v).rank = finrank F₂ (images v) ∧
      ∀ w, (L w).rank ≤ finrank F₂ (images w) := by
  obtain ⟨A,hA⟩ := Stable.encode (images v)
  have he : LinearMap.range A.mulVecLin ≤ LinearMap.range (concatenate v) :=
    (hA.trans (concat_image v).symm).le
  obtain ⟨u,hu⟩ := (concatenate v).rangeRestrict.exists_rightInverse_of_surjective
    (show LinearMap.range (concatenate v).rangeRestrict = ⊤ by
      apply LinearMap.range_eq_top.mpr
      rintro ⟨y,x,rfl⟩
      exact ⟨x,rfl⟩)
  let f := u.comp (A.mulVecLin.codRestrict (LinearMap.range (concatenate v))
    (fun x => he (LinearMap.mem_range_self _ x)))
  have eq : (concatenate v).comp f = A.mulVecLin := by
    apply LinearMap.ext
    intro x
    exact congrArg Subtype.val (LinearMap.congr_fun hu
      (⟨A.mulVecLin x, he (LinearMap.mem_range_self _ x)⟩ : LinearMap.range (concatenate v)))
  let L : (Fin d → E) →ₗ[F₂] Mat F₂ n := {
    toFun w := LinearMap.toMatrix' ((concatenate w).comp f)
    map_add' w w' := by
      rw [← map_add]
      congr 1
      ext x
      simp [concat_apply,Finset.sum_add_distrib]
    map_smul' c w := by
      simp only [RingHom.id_apply,← map_smul]
      congr 1
      ext x
      simp [concat_apply,Finset.mul_sum] }
  have le (w) : (L w).mulVecLin = (concatenate w).comp f :=
    LinearMap.ext (LinearMap.toMatrix'_mulVec _)
  refine ⟨L,?_,?_⟩
  · rw [Matrix.rank,le,eq,hA]
  · intro w
    rw [Matrix.rank,le,← concat_image]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

end
end BinaryMM
