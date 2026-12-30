import BinaryMM.Hankel

/-! A common linear quotient on two planes. At each step we pick a
    functional nonzero on both planes and recurse inside its kernel. -/
namespace BinaryMM.Koszul
open Matrix Module Finset Compression
open scoped Classical
noncomputable section
variable {n k : ℕ}

theorem enlarge (U : Plane n) (hu : finrank F₂ U ≤ k) (hk : k ≤ n) :
    ∃ V : Plane n, U ≤ V ∧ finrank F₂ V = k := by
  by_cases e : finrank F₂ U = k
  · exact ⟨U,le_rfl,e⟩
  have lt : finrank F₂ U < finrank F₂ (Vec n) := by
    rw [finrank_pi,Fintype.card_fin]; omega
  obtain ⟨x,hx⟩ := Submodule.exists_of_finrank_lt U lt
  have out : x ∉ U := by simpa using hx 1 one_ne_zero
  have sz := Submodule.finrank_sup_span_singleton out
  obtain ⟨V,hV,dV⟩ := enlarge (U ⊔ Submodule.span F₂ {x}) (by omega) hk
  exact ⟨V,le_sup_left.trans hV,dV⟩
termination_by k - finrank F₂ U

theorem unit_on (U : Plane n) (hu : 1 ≤ finrank F₂ U) :
    ∃ x ∈ U, ∃ f : Vec n →ₗ[F₂] F₂, f x = 1 := by
  obtain ⟨f,inj⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank F₂ F₂ ≤ finrank F₂ U by simpa using hu)
  obtain ⟨g,hg⟩ := (U.subtype.comp f).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (U.subtype_injective.comp inj))
  exact ⟨_,(f 1).property,g,LinearMap.congr_fun hg 1⟩

theorem shared_unit (U V : Plane n) (hu : 1 ≤ finrank F₂ U) (hv : 1 ≤ finrank F₂ V) :
    ∃ f : Vec n →ₗ[F₂] F₂, (∃ x ∈ U, f x = 1) ∧ (∃ y ∈ V, f y = 1) := by
  obtain ⟨x,hx,f,hf⟩ := unit_on U hu
  obtain ⟨y,hy,g,hg⟩ := unit_on V hv
  have two : ∀ a : F₂, a = 0 ∨ a = 1 := by decide
  rcases two (f y) with fy|fy
  · rcases two (g x) with gx|gx
    · exact ⟨f+g,⟨x,hx,by simp [hf,gx]⟩,⟨y,hy,by simp [hg,fy]⟩⟩
    · exact ⟨g,⟨x,hx,gx⟩,⟨y,hy,hg⟩⟩
  · exact ⟨f,⟨x,hx,hf⟩,⟨y,hy,fy⟩⟩

theorem shared (U V : Plane n) (hu : k ≤ finrank F₂ U) (hv : k ≤ finrank F₂ V) :
    ∃ f : Vec n →ₗ[F₂] Vec k, (∀ a, ∃ x ∈ U, f x = a) ∧ (∀ a, ∃ y ∈ V, f y = a) := by
  induction k generalizing U V with
  | zero =>
    exact ⟨0,fun _ => ⟨0,U.zero_mem,Subsingleton.elim _ _⟩,
      fun _ => ⟨0,V.zero_mem,Subsingleton.elim _ _⟩⟩
  | succ k ih =>
    obtain ⟨f,fu,fv⟩ := shared_unit U V (by omega) (by omega)
    have step (P : Plane n) (hp : k+1 ≤ finrank F₂ P) :
        k ≤ finrank F₂ ↥(P ⊓ LinearMap.ker f) := by
      have dim := rank_restrict P f
      have le := (P.map f).finrank_le
      rw [finrank_self] at le
      omega
    obtain ⟨g,gu,gv⟩ := ih _ _ (step U hu) (step V hv)
    let e : (F₂ × Vec k) ≃ₗ[F₂] Vec (k+1) :=
      LinearEquiv.ofFinrankEq _ _ (by simp [Vec,finrank_prod,add_comm])
    have onto (P : Plane n) (h : ∃ v ∈ P, f v = 1)
        (hg : ∀ a, ∃ x ∈ P ⊓ LinearMap.ker f, g x = a) (a : Vec (k+1)) :
        ∃ x ∈ P, (e.toLinearMap.comp (f.prod g)) x = a := by
      obtain ⟨v,hv,one⟩ := h
      let z := (e.symm a).1 • v
      obtain ⟨x,hx,gx⟩ := hg ((e.symm a).2 - g z)
      have fx : f x = 0 := hx.2
      refine ⟨x+z,P.add_mem hx.1 (P.smul_mem _ hv),?_⟩
      change e (f (x+z),g (x+z)) = a
      rw [map_add,map_add,fx,gx,sub_add_cancel,zero_add,show f z = (e.symm a).1 by
        simp [z,one]]
      exact e.apply_symm_apply a
    exact ⟨_,onto U fu gu,onto V fv gv⟩

variable {L l : ℕ}

theorem shared_grid (U V : Plane n) (hu : L*l ≤ finrank F₂ U) (hv : L*l ≤ finrank F₂ V) :
    ∃ (g : Vec n →ₗ[F₂] Grid L l) (f f' : Grid L l →ₗ[F₂] Vec n),
      (∀ a, f a ∈ U) ∧ (∀ a, f' a ∈ V) ∧ (∀ a, g (f a) = a) ∧ (∀ a, g (f' a) = a) := by
  obtain ⟨h,hu',hv'⟩ := shared U V hu hv
  let e : Vec (L*l) ≃ₗ[F₂] Grid L l :=
    LinearEquiv.ofFinrankEq _ _ (by rw [grid_dim,finrank_pi,Fintype.card_fin])
  let g := e.toLinearMap.comp h
  have lift (P : Plane n) (hp : ∀ a, ∃ x ∈ P, h x = a) :
      ∃ f : Grid L l →ₗ[F₂] Vec n, (∀ a, f a ∈ P) ∧ (∀ a, g (f a) = a) := by
    have surj : Function.Surjective (g.domRestrict P) := by
      intro a
      obtain ⟨x,hx,hxa⟩ := hp (e.symm a)
      exact ⟨⟨x,hx⟩,show e (h x) = a by rw [hxa,e.apply_symm_apply]⟩
    obtain ⟨s,hs⟩ := (g.domRestrict P).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr surj)
    exact ⟨P.subtype.comp s,fun a => (s a).property,fun a => LinearMap.congr_fun hs a⟩
  obtain ⟨f,fu,fe⟩ := lift U hu'
  obtain ⟨f',fv,fe'⟩ := lift V hv'
  exact ⟨g,f,f',fu,fv,fe,fe'⟩

end
end BinaryMM.Koszul
