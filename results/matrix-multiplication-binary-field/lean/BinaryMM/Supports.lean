import BinaryMM.Compression
import Mathlib.LinearAlgebra.Matrix.Dual

/-! Column and row supports for the standard dot product, including
    subspaces on which that product is degenerate. -/
namespace BinaryMM
open Matrix Module Compression
open scoped Classical
noncomputable section
variable {n : ℕ}

def perp (W : Plane n) : Plane n :=
  W.dualAnnihilator.comap (dotProductEquiv F₂ (Fin n)).toLinearMap

theorem mem_perp {W : Plane n} {v : Vec n} :
    v ∈ perp W ↔ ∀ x ∈ W, v ⬝ᵥ x = 0 :=
  Submodule.mem_dualAnnihilator _

theorem perp_anti {W Z : Plane n} (h : W ≤ Z) : perp Z ≤ perp W :=
  Submodule.comap_mono (Submodule.dualAnnihilator_anti h)

theorem perp_dim (W : Plane n) : finrank F₂ W + finrank F₂ (perp W) = n := by
  let e := dotProductEquiv F₂ (Fin n)
  have he := (Submodule.equivMapOfInjective e.symm.toLinearMap e.symm.injective
    W.dualAnnihilator).finrank_eq
  unfold perp
  rw [Submodule.comap_equiv_eq_map_symm,← he,Subspace.finrank_add_finrank_dualAnnihilator_eq,
    finrank_pi,Fintype.card_fin]

@[simp] theorem perp_perp (W : Plane n) : perp (perp W) = W := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx
    apply mem_perp.mpr
    intro y hy
    rw [dotProduct_comm]
    exact mem_perp.mp hy x hx
  · have := perp_dim W
    have := perp_dim (perp W)
    omega

def columns (W : Plane n) : Space n where
  carrier := {A | ∀ x, A.mulVecLin x ∈ W}
  add_mem' := fun {A B} hA hB x => by
    rw [mulVecLin_add,LinearMap.add_apply]
    exact W.add_mem (hA x) (hB x)
  zero_mem' := fun x => by simp
  smul_mem' := fun c A hA x => by
    rw [mulVecLin_apply, smul_mulVec]
    exact W.smul_mem c (hA x)

def rows (V : Plane n) : Space n :=
  (columns V).comap (transposeLinearEquiv (Fin n) (Fin n) F₂ F₂).toLinearMap

theorem rows_perp {A : Mat F₂ n} {K : Plane n} :
    A ∈ rows (perp K) ↔ ∀ x ∈ K, A.mulVecLin x = 0 := by
  change (∀ y, Aᵀ.mulVecLin y ∈ perp K) ↔ _
  constructor
  · intro h x hx
    apply dotProduct_eq_zero_iff.mp
    intro y
    rw [dotProduct_comm, mulVecLin_apply, dotProduct_mulVec,← mulVec_transpose]
    exact mem_perp.mp (h y) x hx
  · intro h y
    apply mem_perp.mpr
    intro x hx
    rw [mulVecLin_apply,mulVec_transpose,← dotProduct_mulVec,← mulVecLin_apply,h x hx]
    simp

theorem mem_strips {A : Mat F₂ n} {W K : Plane n} :
    A ∈ columns W ⊔ rows (perp K) ↔ ∀ x ∈ K, A.mulVecLin x ∈ W := by
  constructor
  · intro h x hx
    obtain ⟨B,hB,C,hC,rfl⟩ := Submodule.mem_sup.mp h
    rw [mulVecLin_add,LinearMap.add_apply,rows_perp.mp hC x hx,add_zero]
    exact hB x
  · intro h
    let L := (A.mulVecLin.domRestrict K).codRestrict W (fun x => h x.val x.property)
    obtain ⟨g,hg⟩ := LinearMap.exists_extend L
    let B := LinearMap.toMatrix' (W.subtype.comp g)
    have he (x : Vec n) : B.mulVecLin x = (g x).val :=
      LinearMap.toMatrix'_mulVec (W.subtype.comp g) x
    refine Submodule.mem_sup.mpr ⟨B,fun x => (he x).symm ▸ (g x).property,
      A - B,rows_perp.mpr ?_,add_sub_cancel _ _⟩
    intro x hx
    have eq : (g x).val = A.mulVecLin x :=
      congrArg Subtype.val (LinearMap.congr_fun hg ⟨x,hx⟩)
    rw [mulVecLin_apply,sub_mulVec,← mulVecLin_apply,← mulVecLin_apply,he,eq,sub_self]

def colSpan (T : Space n) : Plane n :=
  ⨆ A : T, LinearMap.range A.val.mulVecLin
def rowSpan (T : Space n) : Plane n :=
  ⨆ A : T, LinearMap.range A.valᵀ.mulVecLin

theorem col_mem {A : Mat F₂ n} {T : Space n} (hA : A ∈ T) : A ∈ columns (colSpan T) :=
  fun x => (le_iSup (fun B : T => LinearMap.range B.val.mulVecLin) ⟨A,hA⟩)
    (LinearMap.mem_range_self _ x)
theorem row_mem {A : Mat F₂ n} {T : Space n} (hA : A ∈ T) : A ∈ rows (rowSpan T) :=
  fun x => (le_iSup (fun B : T => LinearMap.range B.valᵀ.mulVecLin) ⟨A,hA⟩)
    (LinearMap.mem_range_self _ x)

theorem shrink_strips {T : Space n} {W V : Plane n} (h : T ≤ columns W ⊔ rows V) :
    T ≤ columns (W ⊓ colSpan T) ⊔ rows (V ⊓ rowSpan T) := by
  let K := perp V ⊔ perp (rowSpan T)
  have le : perp K ≤ V ⊓ rowSpan T := by
    have h₁ := perp_anti (show perp V ≤ K from le_sup_left)
    have h₂ := perp_anti (show perp (rowSpan T) ≤ K from le_sup_right)
    simpa only [perp_perp] using le_inf h₁ h₂
  have inc : rows (perp K) ≤ rows (V ⊓ rowSpan T) :=
    fun _ hA x => le (hA x)
  apply le_trans _ (sup_le_sup_left inc _)
  intro A hA
  have hw := h hA
  have hr := row_mem hA
  rw [← perp_perp V] at hw
  rw [← perp_perp (rowSpan T)] at hr
  apply mem_strips.mpr
  intro x hx
  refine ⟨?_,col_mem hA x⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,rows_perp.mp hr z hz,add_zero]
  exact mem_strips.mp hw y hy

theorem rank_strips {A : Mat F₂ n} {W V : Plane n} (h : A ∈ columns W ⊔ rows V) :
    A.rank ≤ finrank F₂ W + finrank F₂ V := by
  obtain ⟨B,hB,C,hC,rfl⟩ := Submodule.mem_sup.mp h
  have one : B.rank ≤ finrank F₂ W :=
    Submodule.finrank_mono (show LinearMap.range B.mulVecLin ≤ W from
      by rintro _ ⟨x,rfl⟩; exact hB x)
  have two : Cᵀ.rank ≤ finrank F₂ V :=
    Submodule.finrank_mono (show LinearMap.range Cᵀ.mulVecLin ≤ V from
      by rintro _ ⟨x,rfl⟩; exact hC x)
  rw [rank_transpose] at two
  unfold Matrix.rank
  rw [mulVecLin_add]
  exact ((Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)).trans (Nat.add_le_add one two)

theorem mean_strips {T : Space n} {W V : Plane n} (h : T ≤ columns W ⊔ rows V) :
    meanRank T ≤ (finrank F₂ W:ℝ) + finrank F₂ V := by
  refine (Finset.expect_le_expect (g:=fun _ => (finrank F₂ W:ℝ) + finrank F₂ V)
    ?_).trans_eq (Fintype.expect_const _)
  intro x _
  exact_mod_cast rank_strips (h x.property)

/-- Lemma 4 with absolute constants. Both strips can even be chosen inside
    the supports of the surviving space. -/
theorem compression (T : Space n) (hn : 1 ≤ n) :
    ∃ (E : Space n) (W V : Plane n), E ≤ T ∧ W ≤ colSpan E ∧ V ≤ rowSpan E ∧
      E ≤ columns W ⊔ rows V ∧
      (finrank F₂ T:ℝ) ≤ finrank F₂ E + 4*(n:ℝ)^(5/3:ℝ) ∧
      (finrank F₂ W:ℝ) + finrank F₂ V ≤ meanRank T + 4*(n:ℝ)^(2/3:ℝ) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let c := (n:ℝ)^(1/3:ℝ)
  have hc : 1 ≤ c := Real.one_le_rpow hn' (by norm_num)
  have hp := Nat.cast_nonneg (α:=ℝ) n
  have pow (j : ℕ) : c^j = (n:ℝ)^((1/3:ℝ)*j) := (Real.rpow_mul_natCast hp _ _).symm
  have hc2 : c^2 = (n:ℝ)^(2/3:ℝ) := by rw [pow]; norm_num
  have hc3 : c^3 = n := by rw [pow]; norm_num
  have hc5 : c^2*n = (n:ℝ)^(5/3:ℝ) := by
    calc
      _ = c^5 := by rw [← hc3]; ring
      _ = _ := by rw [pow]; norm_num
  let m := ⌈c^2⌉₊
  have lo : c^2 ≤ m := Nat.le_ceil _
  have hi : (m:ℝ) ≤ 2*c^2 := by
    have e : (m:ℝ) < c^2+1 := Nat.ceil_lt_add_one (sq_nonneg _)
    nlinarith
  have pos : 0 < (m:ℝ) := by nlinarith
  have div : (n:ℝ)/m ≤ c := (div_le_iff₀ pos).mpr (by
    linarith only [hc3,mul_le_mul_of_nonneg_left lo (show 0 ≤ c by linarith)])
  obtain ⟨E,W,K,le,dim,width,mem⟩ := finite_compression T (m:=m) (by exact_mod_cast pos)
  have inc : E ≤ columns W ⊔ rows (perp K) := fun A hA => mem_strips.mpr (mem A hA)
  refine ⟨E,W ⊓ colSpan E,perp K ⊓ rowSpan E,le,inf_le_right,inf_le_right,
    shrink_strips inc,?_,?_⟩
  · have e : (finrank F₂ T:ℝ) ≤ finrank F₂ E + 2*m*n := by exact_mod_cast dim
    linarith only [e,hc5,mul_le_mul_of_nonneg_right hi hp]
  · have col : (finrank F₂ ↥(W ⊓ colSpan E):ℝ) ≤ finrank F₂ W :=
      Nat.cast_le.mpr (Submodule.finrank_mono inf_le_left)
    have row : (finrank F₂ ↥(perp K ⊓ rowSpan E):ℝ) ≤ finrank F₂ (perp K) :=
      Nat.cast_le.mpr (Submodule.finrank_mono inf_le_left)
    have kdim : (finrank F₂ K:ℝ) + finrank F₂ (perp K) = n := by exact_mod_cast perp_dim K
    have esq := pow_le_pow_left₀ (by positivity) div 2
    rw [← hc2]
    nlinarith only [col,row,width,kdim,esq,div,hc]

end
end BinaryMM
