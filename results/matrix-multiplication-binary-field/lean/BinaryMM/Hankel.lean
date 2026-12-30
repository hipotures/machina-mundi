import BinaryMM.Column

/-! Simultaneous copies of the exterior block. In one test we also
    prescribe the anti-diagonal as an injective coefficient. -/
namespace BinaryMM.Koszul
open Matrix Module Finset Compression
open scoped Classical
noncomputable section

abbrev Grid (L l : ℕ) := Fin L → Fin l → F₂

theorem grid_dim (L l : ℕ) : finrank F₂ (Grid L l) = L*l := by
  simp [Grid,finrank_pi_fintype]

def hankel (L p l s : ℕ) : Grid L l →ₗ[F₂] Grid L (p+1) where
  toFun x b i := ∑ j : Fin l, if i.val+j.val = s then x b j else 0
  map_add' x y := by
    funext b i
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split <;> simp
  map_smul' c x := by
    funext b i
    simp only [RingHom.id_apply,Pi.smul_apply,Finset.smul_sum]
    apply sum_congr rfl
    intro j _
    split <;> simp

variable {L p l n : ℕ}

theorem anti_inj (h : l ≤ p+1) :
    Function.Injective (hankel L p l (l-1)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  funext b j
  let i : Fin (p+1) := ⟨l-1-j.val,by omega⟩
  have e := congrFun (congrFun hx b) i
  change (∑ z : Fin l, if i.val+z.val = l-1 then x b z else 0) = 0 at e
  rw [sum_eq_single j,ite_eq_left (show i.val+j.val = l-1 by simp only [i]; omega)] at e
  · exact e
  · intro z _ hne
    exact ite_eq_right (by simp only [i]; omega)
  · simp

theorem hankel_test (f : Grid L l →ₗ[F₂] Vec n) (ψ : Grid L (p+1) →ₗ[F₂] Vec n)
    (inj : Function.Injective ψ) (Z : Fin (p+l) → Mat F₂ n)
    (coeff : ∀ s x, (Z s).mulVecLin (f x) = ψ (hankel L p l s.val x)) :
    Function.Injective (onVec (p+l) p f Z) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  funext T b j
  let w (a : ℕ) (S : Finset ℕ) := if ha : a < l then readFace v S b ⟨a,ha⟩ else 0
  have eqs : Equations p l 0 w := by
    intro i hi S hs hc
    rw [zero_add,Nat.Ico_zero_eq_range] at hs
    let R : Face (p+l) (p+1) := ⟨S,mem_powersetCard.mpr ⟨hs,hc⟩⟩
    have e := congrFun hv R
    rw [onVec_apply,Pi.zero_apply] at e
    have zero : ∑ s ∈ S, hankel L p l s (readFace v (S.erase s)) = 0 := by
      apply inj
      rw [map_zero,map_sum]
      refine Eq.trans (sum_congr rfl ?_) e
      intro s h
      simp only [pad,dite_eq_left (mem_range.mp (hs h)),coeff,R]
    have eq := congrFun (congrFun zero b) ⟨i,by omega⟩
    simp only [Finset.sum_apply,Pi.zero_apply,hankel,LinearMap.coe_mk,AddHom.coe_mk] at eq
    rw [sum_comm] at eq
    simp only [sum_ite_eq] at eq
    rw [sum_fin_eq_sum_range] at eq
    refine Eq.trans (sum_congr rfl ?_) eq
    intro a ha
    simp only [w,dite_eq_left (mem_range.mp ha),zero_add]
  have z := block p l 0 w eqs j.val j.isLt T.val (by
    rw [zero_add,Nat.Ico_zero_eq_range]; exact face_sub T) (face_size T)
  simpa only [w,dite_eq_left j.isLt,read_val,Pi.zero_apply,Fin.eta] using z

end
end BinaryMM.Koszul
