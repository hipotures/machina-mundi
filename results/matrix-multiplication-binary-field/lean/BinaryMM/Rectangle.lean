import BinaryMM.Lengths
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Matrices supported on a rectangle, including isotropic row spaces. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

variable {n : ℕ}

def rectMap (P V : Plane n) :
    ((Vec n ⧸ perp V) →ₗ[F₂] P) →ₗ[F₂] Mat F₂ n where
  toFun g := LinearMap.toMatrix' (P.subtype.comp (g.comp (perp V).mkQ))
  map_add' _ _ := by simp [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' _ _ := by simp [LinearMap.smul_comp, LinearMap.comp_smul]

theorem rect_eval (P V : Plane n) (g : (Vec n ⧸ perp V) →ₗ[F₂] P) (x : Vec n) :
    (rectMap P V g).mulVecLin x = (g ((perp V).mkQ x)).val :=
  LinearMap.toMatrix'_mulVec _ x

theorem rectangle_dim (P V : Plane n) :
    finrank F₂ ↥(columns P ⊓ rows V) = finrank F₂ P * finrank F₂ V := by
  have inj : Function.Injective (rectMap P V) := by
    intro g f he
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := (perp V).mkQ_surjective v
    apply Subtype.ext
    rw [← rect_eval,← rect_eval,he]
  have im : LinearMap.range (rectMap P V) = columns P ⊓ rows V := by
    ext A
    rw [Submodule.mem_inf,show rows V = rows (perp (perp V)) by rw [perp_perp],rows_perp]
    constructor
    · rintro ⟨g,rfl⟩
      refine ⟨fun x => (rect_eval P V g x).symm ▸ (g _).property,?_⟩
      intro x hx
      have ex : (perp V).mkQ x = 0 := by rwa [← LinearMap.mem_ker,Submodule.ker_mkQ]
      simp only [rect_eval,ex,map_zero,Submodule.coe_zero]
    · rintro ⟨ha,hv⟩
      let g := A.mulVecLin.codRestrict P ha
      have hg : perp V ≤ LinearMap.ker g := fun x hx => Subtype.ext (hv x hx)
      refine ⟨(perp V).liftQ g hg,?_⟩
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro x
      exact rect_eval P V _ x
  have h := (perp V).finrank_quotient_add_finrank
  rw [show finrank F₂ (Vec n) = n by simp [Vec]] at h
  have he := Nat.add_right_cancel (h.trans (perp_dim V).symm)
  rw [← im, LinearMap.finrank_range_of_inj inj,Module.finrank_linearMap F₂ F₂,he,mul_comm]

theorem rectangle_cap {E : Space n} {P V : Plane n}
    (hp : E ≤ columns P) (hv : E ≤ rows V) :
    finrank F₂ E ≤ finrank F₂ P * finrank F₂ V :=
  (Submodule.finrank_mono (le_inf hp hv)).trans_eq (rectangle_dim P V)

end
end BinaryMM
