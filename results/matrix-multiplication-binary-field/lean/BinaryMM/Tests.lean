import BinaryMM.Quotient

/-! Sparse simultaneous witnesses for the two bounds of Lemma 5. -/
namespace BinaryMM.Koszul
open Matrix Module Finset Compression
open scoped Classical
noncomputable section

variable {X Y X' Y' : Type} [AddCommGroup X] [Module F₂ X] [FiniteDimensional F₂ X]
  [AddCommGroup X'] [Module F₂ X'] [FiniteDimensional F₂ X']
  [AddCommGroup Y] [Module F₂ Y] [AddCommGroup Y'] [Module F₂ Y']
  {d n p l L : ℕ} {ι : Type} [Fintype ι]

theorem two_tests (b : ι → Mat F₂ n →ₗ[F₂] F₂)
    (F : (Fin d → Mat F₂ n) →ₗ[F₂] X →ₗ[F₂] Y)
    (G : (Fin d → Mat F₂ n) →ₗ[F₂] X' →ₗ[F₂] Y')
    (Z : Fin d → Mat F₂ n) (hf : Function.Injective (F Z)) (hg : Function.Injective (G Z)) :
    ∃ B, Function.Injective (F B) ∧ Function.Injective (G B) ∧
      (activeOn b B).card + listRank b ≤ Fintype.card ι + (finrank F₂ X + finrank F₂ X') := by
  let J : (Fin d → Mat F₂ n) →ₗ[F₂] (X × X') →ₗ[F₂] (Y × Y') := {
    toFun := fun A => (F A).prodMap (G A)
    map_add' := by intros; simp only [map_add,LinearMap.prodMap_add]
    map_smul' := by intros; simp only [map_smul,LinearMap.prodMap_smul,RingHom.id_apply] }
  have inj : Function.Injective (J Z) := by
    intro x y he
    exact Prod.ext (hf (congrArg Prod.fst he)) (hg (congrArg Prod.snd he))
  obtain ⟨B,hB,sz⟩ := sparse_injective b J Z inj
  rw [finrank_prod] at sz
  exact ⟨B,fun x y h => congrArg Prod.fst (hB (a₁ := (x,0)) (a₂ := (y,0)) (Prod.ext h rfl)),
    fun x y h => congrArg Prod.snd (hB (a₁ := (0,x)) (a₂ := (0,y)) (Prod.ext rfl h)),sz⟩

theorem extend_pair (f g : X →ₗ[F₂] Vec n) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    ∃ e : Vec n ≃ₗ[F₂] Vec n, ∀ x, e (f x) = g x := by
  let a := LinearEquiv.ofInjective f hf
  let b := LinearEquiv.ofInjective g hg
  obtain ⟨e,he⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  refine ⟨e,fun x => ?_⟩
  have eq := he (a x)
  rw [LinearEquiv.trans_apply,a.symm_apply_apply] at eq
  exact eq.symm

def entry (a : Fin d) : (Fin d → Mat F₂ n) →ₗ[F₂] (Vec n →ₗ[F₂] Vec n) where
  toFun Z := (Z a).mulVecLin
  map_add' := by intros; simp only [Pi.add_apply,Matrix.mulVecLin_add]
  map_smul' := by intros; apply LinearMap.ext; intro; simp

theorem with_pivot (b : ι → Mat F₂ n →ₗ[F₂] F₂) (W : Plane n)
    (hl : 1 ≤ l) (hk : l ≤ p+1) (hin : L*l ≤ finrank F₂ W) (hout : L*(p+1) ≤ n) :
    ∃ (B : Fin (p+l) → Mat F₂ n) (a : Fin (p+l)) (f : Grid L l →ₗ[F₂] Vec n),
      (∀ x, f x ∈ W) ∧ Function.Injective (onVec (p+l) p f B) ∧
      Function.Injective (B a).mulVecLin ∧
      (activeOn b B).card + listRank b ≤ Fintype.card ι + ((p+l).choose p * (L*l) + n) := by
  obtain ⟨f₀,inj⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank F₂ (Grid L l) ≤ finrank F₂ W by rw [grid_dim]; exact hin)
  let f := W.subtype.comp f₀
  have hf : Function.Injective f := W.subtype_injective.comp inj
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨ψ,hψ⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank F₂ (Grid L (p+1)) ≤ finrank F₂ (Vec n) by
      rw [grid_dim,finrank_pi,Fintype.card_fin]; exact hout)
  obtain ⟨e,he⟩ := extend_pair f (ψ.comp (hankel L p l (l-1))) hf (hψ.comp (anti_inj hk))
  let a : Fin (p+l) := ⟨l-1,by omega⟩
  let Z (s : Fin (p+l)) : Mat F₂ n :=
    LinearMap.toMatrix' (if s = a then e.toLinearMap else ψ.comp ((hankel L p l s.val).comp g))
  have hi : Function.Injective (onVec (p+l) p f Z) := by
    apply hankel_test f ψ hψ Z
    intro s x
    simp only [mulVecLin_apply,Z,LinearMap.toMatrix'_mulVec]
    by_cases h : s = a
    · subst s; rw [ite_eq_left rfl]; exact he x
    · simp only [ite_eq_right h,LinearMap.comp_apply,show g (f x) = x from LinearMap.congr_fun hg x]
  have hj : Function.Injective (entry a Z) := by
    have eq : entry a Z = e.toLinearMap := by
      apply LinearMap.ext
      intro v
      change Z a *ᵥ v = e v
      simp only [Z,ite_true,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_coe]
    rw [eq]; exact e.injective
  obtain ⟨B,hB,ha,sz⟩ := two_tests b (onVec (p+l) p f) (entry a) Z hi hj
  refine ⟨B,a,f,fun x => (f₀ x).property,hB,ha,?_⟩
  rw [finrank_pi_fintype,sum_const,card_univ,face_card,smul_eq_mul,grid_dim,
    finrank_pi,Fintype.card_fin] at sz
  exact sz

theorem with_planes (b : ι → Mat F₂ n →ₗ[F₂] F₂) (U V : Plane n)
    (hu : L*l ≤ finrank F₂ U) (hv : L*l ≤ finrank F₂ V) (hout : L*(p+1) ≤ n) :
    ∃ (B : Fin (p+l) → Mat F₂ n) (f f' : Grid L l →ₗ[F₂] Vec n),
      (∀ x, f x ∈ U) ∧ (∀ x, f' x ∈ V) ∧ Function.Injective (onVec (p+l) p f B) ∧
      Function.Injective (onVec (p+l) p f' B) ∧
      (activeOn b B).card + listRank b ≤ Fintype.card ι + 2 * ((p+l).choose p * (L*l)) := by
  obtain ⟨g,f,f',fu,fv,fg,fg'⟩ := shared_grid U V hu hv
  obtain ⟨ψ,hψ⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank F₂ (Grid L (p+1)) ≤ finrank F₂ (Vec n) by
      rw [grid_dim,finrank_pi,Fintype.card_fin]; exact hout)
  let Z (s : Fin (p+l)) : Mat F₂ n := LinearMap.toMatrix' (ψ.comp ((hankel L p l s.val).comp g))
  have hi (j : Grid L l →ₗ[F₂] Vec n) (hj : ∀ x, g (j x) = x) :
      Function.Injective (onVec (p+l) p j Z) := by
    apply hankel_test j ψ hψ Z
    intro s x
    simp only [mulVecLin_apply,Z,LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,hj]
  obtain ⟨B,hB,hB',sz⟩ := two_tests b (onVec (p+l) p f) (onVec (p+l) p f') Z
    (hi f fg) (hi f' fg')
  refine ⟨B,f,f',fu,fv,hB,hB',?_⟩
  rw [finrank_pi_fintype,sum_const,card_univ,face_card,smul_eq_mul,grid_dim] at sz
  rw [two_mul]
  exact sz

end
end BinaryMM.Koszul
