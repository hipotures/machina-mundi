import BinaryMM.Pivot

/-! Column action of the Koszul operator. A preserved injective test of
    dimension h cuts the kernel loss down to n (dim W - h) times the
    number of input faces. -/
namespace BinaryMM.Koszul
open Matrix Module Finset Compression
open scoped Classical
noncomputable section

variable {V : Type} [AddCommGroup V] [Module F₂ V] {d p n : ℕ}

def onVec (d p : ℕ) (f : V →ₗ[F₂] Vec n) :
    (Fin d → Mat F₂ n) →ₗ[F₂] ((Face d p → V) →ₗ[F₂] (Face d (p+1) → Vec n)) where
  toFun Z := action d p (fun i => (pad Z i).mulVecLin.comp f)
  map_add' Z Y := by
    apply LinearMap.ext
    intro v
    funext S
    simp only [LinearMap.add_apply,Pi.add_apply,action_apply,LinearMap.comp_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    simp only [pad,dite_eq_left (mem_range.mp (face_sub S hi)),Pi.add_apply,mulVecLin_add,
      LinearMap.add_apply]
  map_smul' c Z := by
    apply LinearMap.ext
    intro v
    funext S
    simp only [RingHom.id_apply,LinearMap.smul_apply,Pi.smul_apply,action_apply,
      LinearMap.comp_apply,Finset.smul_sum]
    apply sum_congr rfl
    intro i hi
    simp only [pad,dite_eq_left (mem_range.mp (face_sub S hi)),Pi.smul_apply,mulVecLin_apply,smul_mulVec]

theorem onVec_apply (f : V →ₗ[F₂] Vec n) (Z : Fin d → Mat F₂ n)
    (v : Face d p → V) (S : Face d (p+1)) :
    onVec d p f Z v S = ∑ i ∈ S.val, (pad Z i).mulVecLin (f (readFace v (S.val.erase i))) :=
  action_apply _ _ _

theorem vec_mono {W : Plane n} {f : V →ₗ[F₂] Vec n} (incl : ∀ x, f x ∈ W)
    (Z : Fin d → Mat F₂ n) (p : ℕ) :
    LinearMap.range (onVec d p f Z) ≤ LinearMap.range (onVec d p W.subtype Z) := by
  rintro _ ⟨v,rfl⟩
  refine ⟨liftMap _ (f.codRestrict W incl) v,?_⟩
  funext S
  rw [onVec_apply,onVec_apply]
  simp_rw [lift_read]
  rfl

theorem kernel_cols {E : Space n} {W : Plane n} (h : E ≤ columns W)
    (Z : Fin d → Mat F₂ n) (p : ℕ) :
    finrank F₂ (LinearMap.ker (flatten p E Z)) ≤
      n * finrank F₂ (LinearMap.ker (onVec d p W.subtype Z)) := by
  let col (j : Fin n) : E →ₗ[F₂] W :=
    ((atVec (Pi.single j 1)).domRestrict E).codRestrict W (fun A => h A.property _)
  let K := LinearMap.ker (flatten p E Z)
  let L := LinearMap.ker (onVec d p W.subtype Z)
  have mem (A : K) (j : Fin n) : liftMap _ (col j) A.val ∈ L := by
    rw [LinearMap.mem_ker]
    funext S
    have e := congrArg (atVec (Pi.single j 1)) (congrFun (show flatten p E Z A.val = 0
      from A.property) S)
    rw [flatten_apply,map_sum,Pi.zero_apply,map_zero] at e
    rw [onVec_apply,Pi.zero_apply]
    refine Eq.trans (sum_congr rfl ?_) e
    intro i _
    rw [lift_read]
    exact mulVec_mulVec (Pi.single j 1) (pad Z i) (readFace A.val (S.val.erase i)).val
  let M : K →ₗ[F₂] (Fin n → L) :=
    LinearMap.pi fun j => ((liftMap _ (col j)).comp K.subtype).codRestrict L (fun A => mem A j)
  have inj : Function.Injective M := by
    intro A B he
    apply Subtype.ext
    funext T
    apply Subtype.ext
    ext i j
    have e : (A.val T).val *ᵥ Pi.single j 1 = (B.val T).val *ᵥ Pi.single j 1 :=
      congrArg Subtype.val (congrFun (congrArg Subtype.val (congrFun he j)) T)
    rw [mulVec_single_one,mulVec_single_one] at e
    exact congrFun e i
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  have free : Module.Free F₂ L := Module.Free.of_divisionRing F₂ L
  have finite : FiniteDimensional F₂ L := inferInstance
  rw [finrank_pi_fintype] at bound
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using bound

theorem column_bound [FiniteDimensional F₂ V] {E : Space n} {W : Plane n}
    (h : E ≤ columns W) {Z : Fin d → Mat F₂ n} {f : V →ₗ[F₂] Vec n}
    (incl : ∀ x, f x ∈ W) (inj : Function.Injective (onVec d p f Z)) :
    d.choose p * finrank F₂ E ≤ flatRank p E Z +
      n * (finrank F₂ W - finrank F₂ V) * d.choose p := by
  have large := Submodule.finrank_mono (vec_mono incl Z p)
  rw [LinearMap.finrank_range_of_inj inj] at large
  have dim := (onVec d p W.subtype Z).finrank_range_add_finrank_ker
  have full := (flatten p E Z).finrank_range_add_finrank_ker
  simp only [finrank_pi_fintype,sum_const,card_univ,smul_eq_mul,face_card] at large dim full
  have small : finrank F₂ (LinearMap.ker (onVec d p W.subtype Z)) ≤
      d.choose p * (finrank F₂ W - finrank F₂ V) := by
    rw [Nat.mul_sub]; omega
  have e := (kernel_cols h Z p).trans (Nat.mul_le_mul_left n small)
  rw [mul_comm (d.choose p),← mul_assoc] at e
  unfold flatRank
  omega

end
end BinaryMM.Koszul
