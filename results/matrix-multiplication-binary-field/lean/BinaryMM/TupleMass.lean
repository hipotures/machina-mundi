import BinaryMM.Supports

/-! A counting shortcut for the stable support lemma. Encode the joint
    image of a tuple by any square projection onto it (n² bits).
    Given that image, use the uniform distribution on the corresponding
    restriction of the original space, independently for each sample. -/
namespace BinaryMM.Stable
open Module Matrix Finset Compression
open scoped Classical BigOperators
noncomputable section

variable {n d : ℕ} {T : Space n}

theorem encode (W : Plane n) : ∃ A : Mat F₂ n, LinearMap.range A.mulVecLin = W := by
  obtain ⟨V,h⟩ := W.exists_isCompl
  let f := W.subtype.comp (W.projectionOnto V h)
  refine ⟨LinearMap.toMatrix' f,?_⟩
  rw [show (LinearMap.toMatrix' f).mulVecLin = f from
    LinearMap.ext (LinearMap.toMatrix'_mulVec f)]
  exact le_antisymm (by rintro _ ⟨x,rfl⟩; exact (W.projectionOnto V h x).property)
    (fun x hx => ⟨x,congrArg Subtype.val (Submodule.projectionOnto_apply_left h ⟨x,hx⟩)⟩)

theorem mean_cost (P : Plane n → Submodule F₂ T) (K : (Fin d → T) → Plane n)
    (mem : ∀ z i, z i ∈ P (K z)) :
    ((finrank F₂ T:ℝ) - 𝔼 z, (finrank F₂ (P (K z)):ℝ)) * d ≤ (n:ℝ)^2 := by
  let U (A : Mat F₂ n) := P (LinearMap.range A.mulVecLin)
  let m (A : Mat F₂ n) (z : Fin d → T) : ℝ := ∏ i, uniform (U A) (z i)
  have mass (A : Mat F₂ n) : ∑ z, m A z = 1 := by
    have e := Fintype.prod_sum (κ:=fun _ : Fin d => T) (fun _ x => uniform (U A) x)
    simpa only [uniform_mass,prod_const_one] using e.symm
  let g (z : Fin d → T) : ℝ := -(finrank F₂ (P (K z)):ℝ) * d
  have bound (z : Fin d → T) : (2:ℝ)^g z ≤ ∑ A, m A z := by
    obtain ⟨A,hA⟩ := encode (K z)
    refine le_trans (le_of_eq ?_) (single_le_sum (f:=fun B => m B z)
      (fun B _ => prod_nonneg (fun _ _ => uniform_nn _ _)) (mem_univ A))
    have eq : U A = P (K z) := congrArg P hA
    unfold m
    rw [eq]
    simp only [uniform,ite_eq_left (mem z _),prod_const,card_univ,
      Fintype.card_fin,g,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  have he := (jensen g).trans (expect_le_expect (s:=univ) (fun z _ => bound z))
  rw [expect_eq_sum_div_card _ (fun z => ∑ A, m A z),sum_comm] at he
  simp only [mass,sum_const,card_univ,nsmul_eq_mul,mul_one,finrank_pi_fintype,smul_eq_mul,
    Fintype.card_fin,binary_card,finrank_matrix,finrank_self] at he
  push_cast at he
  rw [le_div_iff₀ (by positivity)] at he
  apply (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp
  have ge : (𝔼 z, g z) = -(𝔼 z, (finrank F₂ (P (K z)):ℝ)) * d := by
    unfold g
    rw [← expect_mul,expect_neg_distrib]
  rw [show ((finrank F₂ T:ℝ) - 𝔼 z, (finrank F₂ (P (K z)):ℝ)) * d =
    (𝔼 z, g z) + (finrank F₂ T:ℝ) * d by rw [ge]; ring,
    Real.rpow_add (by norm_num),Real.rpow_mul_natCast (by norm_num),
    Real.rpow_natCast,show (n:ℝ)^2 = ((n*n:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
  simpa only [mul_one,← pow_mul,mul_comm (finrank F₂ T)] using he

end
end BinaryMM.Stable
