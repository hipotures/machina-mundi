import BinaryMM.Flatten

/-! Simultaneous sparse tests on operators. No separation assumption on
    the list of forms. The number of unused coordinates is its nullity. -/
namespace BinaryMM.Koszul
open Matrix Module Finset
open scoped Classical
noncomputable section

variable {V U W : Type} [AddCommGroup V] [Module F₂ V] [FiniteDimensional F₂ V]
    [AddCommGroup U] [Module F₂ U] [FiniteDimensional F₂ U]
    [AddCommGroup W] [Module F₂ W]
    {J ι : Type} [Fintype J] [Fintype ι]

def listRank (b : ι → V →ₗ[F₂] F₂) := finrank F₂ (LinearMap.range (LinearMap.pi b))

theorem sparse_matrix (b : ι → V →ₗ[F₂] F₂) {n : ℕ}
    (L : (J → V) →ₗ[F₂] Mat F₂ n) (x : J → V) :
    ∃ y : J → V, (L x).rank ≤ (L y).rank ∧
      (activeOn b y).card + listRank b ≤ Fintype.card ι + n := by
  let K := LinearMap.ker (LinearMap.pi b)
  let e := (Module.finBasis F₂ K).equivFun
  obtain ⟨g,hg⟩ := e.toLinearMap.exists_extend
  let b' : ι ⊕ Fin (finrank F₂ K) → V →ₗ[F₂] F₂ :=
    Sum.elim b (fun j => (LinearMap.proj j).comp g)
  have sep : Function.Injective (LinearMap.pi b') := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    have mem : v ∈ K := show LinearMap.pi b v = 0 from funext fun i => congrFun hv (.inl i)
    have h : e ⟨v,mem⟩ = 0 := by
      change e.toLinearMap ⟨v,mem⟩ = 0
      rw [← hg]
      exact funext fun j => congrFun hv (.inr j)
    exact congrArg Subtype.val (e.injective (h.trans (map_zero e).symm))
  obtain ⟨y,hy,hw⟩ := sparse_tuple b' sep (K:=Unit) (m:=fun _ => n) (fun _ => L) x
  have bound : (activeOn b y).card ≤ (activeOn b' y).card := by
    apply card_le_card_of_injOn Sum.inl _ Sum.inl_injective.injOn
    intro i hi
    simp only [activeOn,mem_coe,mem_filter,b',Sum.elim_inl] at hi ⊢
    exact ⟨mem_univ _,hi.2⟩
  simp only [Fintype.card_sum,Fintype.card_fin,sum_const,card_univ,
    Fintype.card_unit,one_smul] at hw
  have hdim : listRank b + finrank F₂ K = finrank F₂ V :=
    LinearMap.finrank_range_add_finrank_ker _
  have small : (L x).rank ≤ n := by simpa using rank_le_card_width (L x)
  refine ⟨y,hy (),?_⟩
  omega

omit [FiniteDimensional F₂ V] in
theorem test (F : V →ₗ[F₂] U →ₗ[F₂] W) (x : V) (inj : Function.Injective (F x)) :
    ∃ L : V →ₗ[F₂] Mat F₂ (finrank F₂ U), L x = 1 ∧
      ∀ y, (L x).rank ≤ (L y).rank → Function.Injective (F y) := by
  let e := (Module.finBasis F₂ U).equivFun
  obtain ⟨g,hg⟩ := (F x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let A : V →ₗ[F₂] (Vec (finrank F₂ U) →ₗ[F₂] Vec (finrank F₂ U)) := {
    toFun := fun v => (e.toLinearMap.comp g).comp ((F v).comp e.symm.toLinearMap)
    map_add' := by intros; simp only [map_add,LinearMap.add_comp,LinearMap.comp_add]
    map_smul' := by intros; apply LinearMap.ext; intro z; simp }
  let L := LinearMap.toMatrix'.toLinearMap.comp A
  have hx : L x = 1 := by
    have h : A x = LinearMap.id := by
      apply LinearMap.ext
      intro v
      change e (g (F x (e.symm v))) = v
      rw [show g (F x (e.symm v)) = e.symm v from LinearMap.congr_fun hg _,e.apply_symm_apply]
    change LinearMap.toMatrix' (A x) = 1
    rw [h,LinearMap.toMatrix'_id]
  refine ⟨L,hx,?_⟩
  intro y h
  have hr : finrank F₂ U ≤ finrank F₂ (LinearMap.range (A y)) := by
    rw [hx,rank_one,Fintype.card_fin] at h
    have eq : (L y).mulVecLin = A y := LinearMap.ext fun v =>
      LinearMap.toMatrix'_mulVec (A y) v
    rwa [Matrix.rank,eq] at h
  have hi : Function.Injective (A y) := by
    have dim := (A y).finrank_range_add_finrank_ker
    rw [finrank_pi,Fintype.card_fin] at dim
    rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
    omega
  intro a b hab
  apply e.injective
  apply hi
  change e (g (F y (e.symm (e a)))) = e (g (F y (e.symm (e b))))
  rw [e.symm_apply_apply,e.symm_apply_apply,hab]

theorem sparse_injective (b : ι → V →ₗ[F₂] F₂)
    (F : (J → V) →ₗ[F₂] U →ₗ[F₂] W) (x : J → V) (inj : Function.Injective (F x)) :
    ∃ y : J → V, Function.Injective (F y) ∧
      (activeOn b y).card + listRank b ≤ Fintype.card ι + finrank F₂ U := by
  obtain ⟨L,_,h⟩ := test F x inj
  obtain ⟨y,hy,hw⟩ := sparse_matrix b L x
  exact ⟨y,h y hy,hw⟩

end
end BinaryMM.Koszul
