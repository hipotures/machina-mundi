import BinaryMM.ExteriorLimit
import BinaryMM.Stability

/-! The transpose pairing and the three ways to read a binary formula. -/
namespace BinaryMM
open Matrix Module Compression Koszul
open scoped Classical
noncomputable section

variable {n : ℕ}

abbrev trm (n : ℕ) := transposeLinearEquiv (Fin n) (Fin n) F₂ F₂

def dotMat (n : ℕ) : Mat F₂ n →ₗ[F₂] Form n where
  toFun X := (traceLinearMap _ F₂ F₂).comp (LinearMap.mulLeft F₂ Xᵀ)
  map_add' X Y := by
    apply LinearMap.ext
    intro B
    change ((X+Y)ᵀ * B).trace = (Xᵀ * B).trace + (Yᵀ * B).trace
    rw [transpose_add,Matrix.add_mul,trace_add]
  map_smul' c X := by
    apply LinearMap.ext
    intro B
    change ((c • X)ᵀ * B).trace = c • (Xᵀ * B).trace
    rw [transpose_smul,Matrix.smul_mul,trace_smul]

theorem dot_bij (n : ℕ) : Function.Bijective (dotMat n) := by
  have inj : Function.Injective (dotMat n) := by
    intro A B he
    ext i j
    have e : (Aᵀ * single i j 1).trace = (Bᵀ * single i j 1).trace :=
      LinearMap.congr_fun he (single i j 1)
    simpa [trace_mul_single] using e
  have eq : finrank F₂ (Mat F₂ n) = finrank F₂ (Form n) := Subspace.dual_finrank_eq.symm
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj⟩

def pairing (n : ℕ) : Mat F₂ n ≃ₗ[F₂] Form n :=
  LinearEquiv.ofBijective _ (dot_bij n)

theorem pair_eq (X B : Mat F₂ n) : pairing n X B = (Xᵀ * B).trace := rfl

theorem pair_comm (X B : Mat F₂ n) : pairing n X B = pairing n B X := by
  rw [pair_eq,pair_eq,← trace_transpose (Xᵀ * B),transpose_mul,transpose_transpose]

theorem pair_swap (X A B : Mat F₂ n) : pairing n X (A * B) = pairing n B (Aᵀ * X) := by
  rw [pair_comm B,pair_eq,pair_eq,transpose_mul,transpose_transpose,Matrix.mul_assoc]

theorem pair_first (X A B : Mat F₂ n) : pairing n X (A * B) = pairing n A (X * Bᵀ) := by
  rw [pair_comm A,pair_eq,pair_eq,transpose_mul,transpose_transpose,← Matrix.mul_assoc,
    trace_mul_cycle]

theorem pair_ext {B C : Mat F₂ n} (h : ∀ X, pairing n X B = pairing n X C) : B = C := by
  apply (pairing n).injective
  apply LinearMap.ext
  intro X
  rw [pair_comm B,pair_comm C,h]

theorem pair_zero {B : Mat F₂ n} (h : ∀ X, pairing n X B = 0) : B = 0 :=
  pair_ext fun X => (h X).trans (map_zero (pairing n X)).symm

theorem pair_rep (X : Mat F₂ n) (a : Form n) : pairing n X ((pairing n).symm a) = a X := by
  rw [pair_comm,LinearEquiv.apply_symm_apply]

def transSpace (E : Space n) : Space n := E.map (trm n).toLinearMap

theorem trans_mem {X : Mat F₂ n} {E : Space n} : X ∈ transSpace E ↔ Xᵀ ∈ E := by
  constructor
  · rintro ⟨A,hA,rfl⟩
    change Aᵀᵀ ∈ E
    rwa [transpose_transpose]
  · intro h
    exact ⟨Xᵀ,h,transpose_transpose X⟩

@[simp] theorem trans_dim (E : Space n) : finrank F₂ (transSpace E) = finrank F₂ E :=
  (Submodule.equivMapOfInjective (trm n).toLinearMap (trm n).injective E).finrank_eq.symm

def preT (a : Form n) : Form n := a.comp (trm n).toLinearMap

theorem preT_apply (a : Form n) (X : Mat F₂ n) : preT a X = a Xᵀ := rfl

variable {ι : Type}

def nulls (a : ι → Form n) : Space n := LinearMap.ker (LinearMap.pi a)

theorem mem_nulls {a : ι → Form n} {X : Mat F₂ n} :
    X ∈ nulls a ↔ ∀ i, a i X = 0 :=
  ⟨fun h i => congrFun (show LinearMap.pi a X = 0 from h) i,fun h => funext h⟩

theorem nulls_dim (a : ι → Form n) :
    listRank a + finrank F₂ (nulls a) = n^2 := by
  exact (LinearMap.pi a).finrank_range_add_finrank_ker.trans (by
    rw [finrank_matrix,finrank_self,Fintype.card_fin,mul_one,sq])

theorem nulls_trans (a : ι → Form n) :
    nulls (fun i => preT (a i)) = transSpace (nulls a) := by
  ext X
  rw [trans_mem,mem_nulls,mem_nulls]
  rfl

@[simp] theorem rank_preT (a : ι → Form n) :
    listRank (fun i => preT (a i)) = listRank a := by
  have e := nulls_dim (fun i => preT (a i))
  rw [nulls_trans,trans_dim] at e
  exact Nat.add_right_cancel (e.trans (nulls_dim a).symm)

end
end BinaryMM
