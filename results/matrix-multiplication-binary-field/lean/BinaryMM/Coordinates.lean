import BinaryMM.Minors
import BinaryMM.Slice

/-! Extracting coordinates from a separating family and sparsifying a tuple in them. -/
namespace BinaryMM
open Matrix Module Finset
noncomputable section
variable {V ι : Type} [AddCommGroup V] [Module F₂ V] [FiniteDimensional F₂ V] [Fintype ι]

theorem coordinates (b : ι → V →ₗ[F₂] F₂) (sep : Function.Injective (LinearMap.pi b)) :
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → ι) (e : V ≃ₗ[F₂] (κ → F₂)),
      Function.Injective a ∧ ∀ x j, e x j = b (a j) x := by
  classical
  obtain ⟨κ,a,ha,sp,li⟩ := exists_linearIndependent' F₂ b
  let : Fintype κ := Fintype.ofInjective a ha
  have full : Submodule.span F₂ (Set.range b) = ⊤ := by
    apply top_unique
    intro f _
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    rw [← LinearMap.ker_pi, LinearMap.ker_eq_bot.mpr sep]
    exact bot_le
  let L : V →ₗ[F₂] (κ → F₂) := LinearMap.pi (b ∘ a)
  have hinj : Function.Injective L := by
    intro x y he
    apply sep
    funext j
    have mem : b j ∈ Submodule.span F₂ (Set.range (b ∘ a)) := by rw [sp,full]; trivial
    change b j x = b j y
    refine Submodule.span_induction (p := fun f _ => f x = f y) ?_ ?_ ?_ ?_ mem
    · rintro _ ⟨i,rfl⟩
      exact congrFun he i
    · rfl
    · intro f g _ _ hf hg
      exact congrArg₂ (· + ·) hf hg
    · intro c f _ hf
      exact congrArg (c • ·) hf
  have dim := finrank_span_eq_card li
  rw [sp,full,finrank_top,show finrank F₂ (V →ₗ[F₂] F₂) = finrank F₂ V from
    Subspace.dual_finrank_eq,← finrank_pi F₂] at dim
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hinj
  exact ⟨κ,inferInstance,a,LinearEquiv.ofBijective L ⟨hinj,surj⟩,ha,fun _ _ => rfl⟩

variable {J K : Type} [Fintype J] [Fintype K]

open scoped Classical in
def activeOn (b : ι → V →ₗ[F₂] F₂) (v : J → V) : Finset ι :=
  univ.filter fun i => ∃ j, b i (v j) ≠ 0

/-- For a tuple indexed by J, count each form only once, regardless of how
    many tuple entries activate it. The matrix sizes may depend on the test. -/
theorem sparse_tuple (b : ι → V →ₗ[F₂] F₂) (sep : Function.Injective (LinearMap.pi b))
    {m : K → ℕ} (L : ∀ i : K, (J → V) →ₗ[F₂] Mat F₂ (m i)) (v : J → V) :
    ∃ w : J → V, (∀ i, (L i v).rank ≤ (L i w).rank) ∧
      (activeOn b w).card + finrank F₂ V ≤ Fintype.card ι + ∑ i, (L i v).rank := by
  classical
  obtain ⟨κ,inst,a,e,ha,he⟩ := coordinates b sep
  let := inst
  let unzip : (J × κ → F₂) →ₗ[F₂] (J → V) := {
    toFun := fun z j => e.symm (fun i => z (j,i))
    map_add' := by intro x y; funext j; exact map_add e.symm (fun i => x (j,i)) (fun i => y (j,i))
    map_smul' := by intro c x; funext j; exact map_smul e.symm c (fun i => x (j,i)) }
  let x : J × κ → F₂ := fun p => e (v p.1) p.2
  have hx : unzip x = v := funext fun j => e.symm_apply_apply (v j)
  obtain ⟨y,hy,hw⟩ := sparse_ranks (m:=m) (fun i => (L i).comp unzip) x
  simp only [LinearMap.comp_apply,hx] at hy hw
  refine ⟨unzip y,hy,?_⟩
  let I := univ.image a
  let S := univ.filter fun i => y i ≠ 0
  have inc : activeOn b (unzip y) ⊆ Iᶜ ∪ S.image (fun p => a p.2) := by
    intro i hi
    obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
    by_cases h : i ∈ I
    · obtain ⟨k,_,rfl⟩ := mem_image.mp h
      rw [← he] at hj
      change e (e.symm (fun l => y (j,l))) k ≠ 0 at hj
      rw [e.apply_symm_apply] at hj
      exact mem_union_right _ (mem_image.mpr ⟨(j,k),mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩)
    · exact mem_union_left _ (mem_compl.mpr h)
  have size := (card_le_card inc).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le) _))
  have card : I.card = finrank F₂ V := by
    rw [e.finrank_eq,finrank_pi]
    exact (card_image_of_injective _ ha).trans card_univ
  have bound : I.card ≤ Fintype.card ι := card_le_univ _
  rw [card_compl,card] at size
  rw [card] at bound
  change S.card ≤ _ at hw
  omega

end
end BinaryMM
