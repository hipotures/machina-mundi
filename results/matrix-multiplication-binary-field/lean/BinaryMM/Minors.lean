import BinaryMM.Sparse

/-! Simultaneous preservation of ranks by sparse evaluation.
We take a determinant after two fixed changes of basis. This also handles rank zero. -/
namespace BinaryMM
open Matrix MvPolynomial Finset
noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}

def linearPoly (f : (ι → F₂) →ₗ[F₂] F₂) : MvPolynomial ι F₂ :=
  ∑ i, X i * C (f (Pi.basisFun F₂ ι i))

@[simp] theorem eval_linearPoly (f : (ι → F₂) →ₗ[F₂] F₂) (x : ι → F₂) :
    eval x (linearPoly f) = f x := by
  simpa [linearPoly, map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul] using
    congrArg f ((Pi.basisFun F₂ ι).sum_repr x)

theorem degree_linearPoly (f : (ι → F₂) →ₗ[F₂] F₂) :
    (linearPoly f).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  simp

omit [Fintype ι] in
theorem degree_det (P : Mat (MvPolynomial ι F₂) n)
    (h : ∀ i j, (P i j).totalDegree ≤ 1) : P.det.totalDegree ≤ n := by
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ _
  rw [Units.smul_def]
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  exact (sum_le_sum fun i _ => h (σ i) i).trans (by simp)

theorem rank_polynomial (L : (ι → F₂) →ₗ[F₂] Mat F₂ n) (x : ι → F₂) :
    ∃ p : MvPolynomial ι F₂, p.totalDegree ≤ (L x).rank ∧ eval x p ≠ 0 ∧
      ∀ y, eval y p ≠ 0 → (L x).rank ≤ (L y).rank := by
  obtain ⟨V,U,e,_,_,form⟩ := (L x).exists_rank_normal_form
  let ix : Fin (L x).rank → Fin n := fun i => e.symm (.inl i)
  let A := (LinearMap.mulRight F₂ U).comp ((LinearMap.mulLeft F₂ V).comp L)
  let P : Mat (MvPolynomial ι F₂) (L x).rank := Matrix.of fun i j =>
    linearPoly ((entryLinearMap F₂ F₂ (ix i) (ix j)).comp A)
  have he (y : ι → F₂) : eval y P.det = ((V * L y * U).submatrix ix ix).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply]
    exact eval_linearPoly ((entryLinearMap F₂ F₂ (ix i) (ix j)).comp A) y
  refine ⟨P.det, degree_det _ (fun i j => degree_linearPoly _), ?_, ?_⟩
  · have eq : (V * L x * U).submatrix ix ix = 1 := by
      rw [form]
      ext i j
      simp only [ix, submatrix_apply, Equiv.apply_symm_apply, fromBlocks_apply₁₁]
    rw [he,eq,det_one]
    exact one_ne_zero
  · intro y hy
    rw [he] at hy
    have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy)
    have bound := (rank_submatrix_le (V * L y * U) ix ix).trans
      ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
    rwa [rank_of_isUnit _ hu, Fintype.card_fin] at bound

theorem sparse_ranks {κ : Type} [Fintype κ] {m : κ → ℕ}
    (L : ∀ i : κ, (ι → F₂) →ₗ[F₂] Mat F₂ (m i)) (x : ι → F₂) :
    ∃ y : ι → F₂, (∀ i, (L i x).rank ≤ (L i y).rank) ∧
      (univ.filter fun q => y q ≠ 0).card ≤ ∑ i, (L i x).rank := by
  classical
  choose p hp hval hpres using fun i => rank_polynomial (L i) x
  have hn : eval x (∏ i, p i) ≠ 0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun i _ => hval i
  obtain ⟨y,hy,hw⟩ := sparse_eval _ _ hn
  rw [map_prod] at hy
  exact ⟨y, fun i => hpres i y (prod_ne_zero_iff.mp hy i (mem_univ i)),
    hw.trans ((totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ => hp i))⟩

end
end BinaryMM
