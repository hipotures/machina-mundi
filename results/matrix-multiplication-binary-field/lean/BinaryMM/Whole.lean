import BinaryMM.Weight
import BinaryMM.Sequence

/-! A direct lower bound for the mean rank of a uniform binary matrix,
    and the unconditional coefficient 3. -/
namespace BinaryMM
open Matrix Module Finset Filter Topology
open scoped BigOperators Classical ENNReal
noncomputable section
variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → F₂

def atVec (x : Vec n) : Mat F₂ n →ₗ[F₂] Vec n where
  toFun := fun A => A.mulVecLin x
  map_add' := fun A B => add_mulVec A B x
  map_smul' := fun c A => smul_mulVec c A x

theorem atVec_surjective {x : Vec n} (hx : x ≠ 0) : Function.Surjective (atVec x) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have one := (binary_cases (x j)).resolve_left hj
  intro y
  refine ⟨Matrix.of fun i k => if k = j then y i else 0,?_⟩
  ext i
  simp [atVec, mulVec, dotProduct, one, ite_mul]

theorem binary_card (V : Type) [AddCommGroup V] [Module F₂ V] [Fintype V] :
    Fintype.card V = 2^finrank F₂ V := by
  simpa [ZMod.card] using Module.card_fintype (Module.finBasis F₂ V)

private theorem loss (A : Mat F₂ n) :
    (n:ℝ) - A.rank + 1 ≤ ∑ v, if A.mulVecLin v = 0 then (1:ℝ) else 0 := by
  let L := A.mulVecLin
  have dim := LinearMap.finrank_range_add_finrank_ker L
  rw [finrank_pi,Fintype.card_fin] at dim
  have eq : #({x | A.mulVecLin x = 0} : Finset (Vec n)) =
      Fintype.card (LinearMap.ker L) := by
    rw [← Fintype.card_subtype]; exact Fintype.card_congr (Equiv.refl _)
  have h : finrank F₂ (LinearMap.ker L) + 1 ≤ 2^finrank F₂ (LinearMap.ker L) :=
    Nat.lt_two_pow_self
  rw [sum_boole,eq,binary_card]
  have dr : (A.rank:ℝ) + finrank F₂ (LinearMap.ker L) = n := by exact_mod_cast dim
  have he : (finrank F₂ (LinearMap.ker L):ℝ) + 1 ≤ ((2^finrank F₂ (LinearMap.ker L):ℕ):ℝ) := by
    exact_mod_cast h
  linarith

theorem full_mean (n : ℕ) : (n:ℝ) - 1 ≤ meanRank (⊤ : Space n) := by
  let M := (⊤ : Space n)
  let c := (Fintype.card (Vec n):ℝ)
  have hc : 0 < c := by unfold c; positivity
  let f := fun v : Vec n => if v = 0 then (1:ℝ) else 0
  have count : (∑ v, f v) = 1 := by simp [f]
  have avg (v : Vec n) : (𝔼 A : M, f (A.val.mulVecLin v)) ≤ f v + 1/c := by
    by_cases h : v = 0
    · simp [h,f,hc.le]
    have surj : Function.Surjective ((atVec v).comp M.subtype) := by
      intro y
      obtain ⟨A,hA⟩ := atVec_surjective h y
      exact ⟨⟨A,Submodule.mem_top⟩,hA⟩
    refine le_of_eq ((expect_surj surj f).trans ?_)
    rw [expect_eq_sum_div_card,count,card_univ,show f v = 0 by simp [f,h],zero_add]
  have upper := sum_le_sum (s:=univ) (fun v _ => avg v)
  rw [← expect_sum_comm, sum_add_distrib, count, sum_const,card_univ,nsmul_eq_mul] at upper
  have bound : (𝔼 A : M, ∑ v, f (A.val.mulVecLin v)) ≤ 2 := by
    refine upper.trans_eq ?_
    change 1 + c * (1/c) = 2
    rw [mul_one_div_cancel hc.ne']
    norm_num
  have low := expect_le_expect (s:=univ) (fun A (_ : A ∈ (univ : Finset M)) => loss A.val)
  rw [expect_add_distrib,expect_sub_distrib,Fintype.expect_const,Fintype.expect_const] at low
  have e : (n:ℝ) - meanRank M + 1 ≤ 2 := low.trans bound
  unfold M at e
  linarith

def Formula.whole {r : ℕ} (f : Formula F₂ n r) : Restricted (⊤ : Space n) (Fin r) where
  left := f.left
  right i := (f.right i).domRestrict ⊤
  out := f.out
  correct A B := f.correct A B.val

theorem finite_three (n : ℕ) :
    3*(n:ℝ)^2 - 2*n - 4*n*Real.sqrt n ≤ rank F₂ n := by
  have h := (chosen n).whole.weight_bound
  rw [finrank_top,finrank_matrix,finrank_self,Fintype.card_fin,Fintype.card_fin] at h
  push_cast at h
  linarith only [h,mul_le_mul_of_nonneg_left (full_mean n) (by positivity : 0 ≤ (n:ℝ))]

theorem lower_three : ENNReal.ofReal 3 ≤ lowerLimit F₂ := by
  have top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n : ℕ => 3 - 2 / (n:ℝ) - 4 / Real.sqrt n) atTop (𝓝 3) := by
    have e := ((tendsto_const_nhds (x:=(3:ℝ))).sub
      ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop top)).sub
        ((tendsto_const_nhds (x:=(4:ℝ))).div_atTop (Real.tendsto_sqrt_atTop.comp top))
    simpa using e
  rw [← (ENNReal.tendsto_ofReal lim).liminf_eq]
  unfold lowerLimit
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply ENNReal.ofReal_le_ofReal
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have sq := Real.sqrt_pos.mpr pos
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)]
  refine le_trans (le_of_eq ?_) (finite_three n)
  have eq : (n:ℝ) / Real.sqrt n = Real.sqrt n := by
    rw [div_eq_iff sq.ne',Real.mul_self_sqrt pos.le]
  calc
    _ = 3*(n:ℝ)^2 - 2*n - 4*n*((n:ℝ)/Real.sqrt n) := by field_simp
    _ = _ := by rw [eq]

theorem SliceLimit.three {N R t u} (a : SliceLimit N R t u) : 3 ≤ R := by
  by_contra! h
  have low := (ENNReal.tendsto_ofReal a.coeff).liminf_eq
  have lhs : lowerLimit F₂ ≤ ENNReal.ofReal R := by
    rw [← low]
    exact a.grows.liminf_le_liminf_comp (u:=fun n => ENNReal.ofReal (ratio n))
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 3)).mpr h |>.not_ge
    (lower_three.trans lhs)

end
end BinaryMM
