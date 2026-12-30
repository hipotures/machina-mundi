import BinaryMM.Formula
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Finite inequalities at a single slice. The output annihilator is
    represented in the algebraic dual, so it requires no choice of basis. -/
namespace BinaryMM
open Matrix Module LinearMap
noncomputable section
variable {K : Type*} [Field K] {n r : ℕ}

theorem sylvester {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module K U] [Module K V] [Module K W] [Module.Finite K U] [Module.Finite K V]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) :
    finrank K (range f) + finrank K (range g) ≤
      finrank K V + finrank K (range (g.comp f)) := by
  let d := g.domRestrict (range f)
  let inc : ker d →ₗ[K] ker g :=
    ((range f).subtype.comp (ker d).subtype).codRestrict (ker g) fun x => x.property
  have inj : Function.Injective inc := by
    intro x y he
    have h := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext h)
  have small := finrank_le_finrank_of_injective inj
  have h := finrank_range_add_finrank_ker d
  have e : range d = range (g.comp f) := by
    rw [range_comp]
    exact range_domRestrict _ _
  rw [e] at h
  have := finrank_range_add_finrank_ker g
  omega

/-- Each column independently ranges over the image of A. -/
theorem rank_mulLeft (A : Mat K n) :
    finrank K (range (mulLeft K A)) = n * A.rank := by
  let L := mulLeft K A
  let col : range L →ₗ[K] (Fin n → range A.mulVecLin) := {
    toFun := fun M j => ⟨fun i => M.val i j, by
      obtain ⟨B,hB⟩ := M.property
      exact ⟨fun i => B i j, by rw [← hB]; rfl⟩⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have bij : Function.Bijective col := by
    constructor
    · intro M N eq
      apply Subtype.ext
      ext i j
      exact congrFun (congrArg Subtype.val (congrFun eq j)) i
    · intro y
      choose b hb using fun j => (y j).property
      let B : Mat K n := Matrix.of fun i j => b j i
      refine ⟨L.rangeRestrict B, ?_⟩
      funext j
      exact Subtype.ext (hb j)
  simpa [Matrix.rank, finrank_pi_fintype, L] using
    (LinearEquiv.ofBijective col bij).finrank_eq

theorem rank_mulRight (A : Mat K n) :
    finrank K (range (mulRight K A)) = n * A.rank := by
  let tr := transposeLinearEquiv (Fin n) (Fin n) K K
  have eq : (range (mulRight K A)).map tr.toLinearMap = range (mulLeft K Aᵀ) := by
    ext B
    constructor
    · rintro ⟨M,⟨C,rfl⟩,rfl⟩
      exact ⟨Cᵀ, (transpose_mul C A).symm⟩
    · rintro ⟨C,rfl⟩
      refine ⟨Cᵀ * A, ⟨Cᵀ,rfl⟩, ?_⟩
      change (Cᵀ * A)ᵀ = Aᵀ * C
      simp
  rw [(Submodule.equivMapOfInjective tr.toLinearMap tr.injective (range (mulRight K A))).finrank_eq, eq, rank_mulLeft, rank_transpose]

namespace Formula
variable (f : Formula F₂ n r)
abbrev Active (A : Mat F₂ n) := {i : Fin r // f.left i A ≠ 0}

def readB (A : Mat F₂ n) : Mat F₂ n →ₗ[F₂] (f.Active A → F₂) :=
  LinearMap.pi fun i => f.right i.val

def emit (A : Mat F₂ n) : (f.Active A → F₂) →ₗ[F₂] Mat F₂ n :=
  ∑ i : f.Active A, (LinearMap.proj i).smulRight (f.out i.val)

theorem slice_eq (A : Mat F₂ n) :
    (f.emit A).comp (f.readB A) = mulLeft F₂ A := by
  have binary (x : F₂) (hx : x ≠ 0) : x = 1 := by revert hx x; decide
  apply LinearMap.ext
  intro B
  change f.emit A (f.readB A B) = A * B
  rw [f.correct, ← Fintype.sum_subtype_add_sum_subtype (fun i => f.left i A ≠ 0)]
  have zero : ∑ i : {i : Fin r // ¬ f.left i A ≠ 0},
      (f.left i.val A * f.right i.val B) • f.out i.val = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [not_not.mp i.property]
  rw [zero, add_zero]
  unfold emit
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [binary _ i.property, one_mul]
  rfl

/-- The nonasymptotic dimension inequality behind (4.1). -/
theorem slice_bound (A : Mat F₂ n) :
    2 * n^2 ≤ Fintype.card (f.Active A) + finrank F₂ (ker (f.readB A)) +
      finrank F₂ (ker (f.emit A).dualMap) + n * A.rank := by
  have h := sylvester (K:=F₂) (f.readB A) (f.emit A)
  rw [f.slice_eq, rank_mulLeft, finrank_pi] at h
  have ha := finrank_range_add_finrank_ker (f.readB A)
  have hb := finrank_range_add_finrank_ker (f.emit A).dualMap
  rw [finrank_range_dualMap_eq_finrank_range] at hb
  simp only [Subspace.dual_finrank_eq, finrank_matrix, Fintype.card_fin, finrank_self,
    mul_one] at ha hb
  rw [pow_two]
  omega

end Formula
end
end BinaryMM
