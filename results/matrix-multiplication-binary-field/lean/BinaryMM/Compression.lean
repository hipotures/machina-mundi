import BinaryMM.History

/-! Finite compression. K denotes the subspace on which the image is
    required to land in W. The corresponding row strip has width codim K. -/
namespace BinaryMM.Compression
open Matrix Module Finset
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem rank_restrict {V Z : Type} [AddCommGroup V] [AddCommGroup Z]
    [Module F₂ V] [Module F₂ Z] [FiniteDimensional F₂ V]
    (U : Submodule F₂ V) (L : V →ₗ[F₂] Z) :
    finrank F₂ (U.map L) + finrank F₂ ↥(U ⊓ LinearMap.ker L) = finrank F₂ U := by
  have r := LinearMap.finrank_range_add_finrank_ker (L.domRestrict U)
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict] at r
  let A := (LinearMap.ker L).comap U.subtype
  have e := (Submodule.equivMapOfInjective U.subtype U.subtype_injective A).finrank_eq
  unfold A at e
  rw [Submodule.map_comap_eq,Submodule.range_subtype] at e
  rw [← e]
  exact r

theorem cost (U : Space n) (W : Plane n) (x : Vec n) :
    inc U W x + finrank F₂ ↥(U ⊓ W.comap (atVec x)) = finrank F₂ U := by
  have e := rank_restrict U (W.mkQ.comp (atVec x))
  rw [Submodule.map_comp,LinearMap.ker_comp, Submodule.ker_mkQ] at e
  have h := rank_restrict (reach U x) W.mkQ
  rw [Submodule.ker_mkQ, inf_comm] at h
  have he := inc_dim U W x
  unfold reach at h he
  omega

theorem impose (U : Space n) (W : Plane n) (s : Finset (Vec n)) {m : ℕ}
    (hs : ∀ x ∈ s, inc U W x ≤ m) :
    ∃ E : Space n, E ≤ U ∧ finrank F₂ U ≤ finrank F₂ E + s.card*m ∧
      ∀ A ∈ E, ∀ x ∈ s, A.mulVecLin x ∈ W := by
  induction s using Finset.induction_on with
  | empty => exact ⟨U,le_rfl,by simp, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨E,le,dim,incE⟩ := ih (fun y hy => hs y (mem_insert_of_mem hy))
    refine ⟨E ⊓ W.comap (atVec x),inf_le_left.trans le,?_,?_⟩
    · have h : inc E W x ≤ inc U W x :=
        Nat.sub_le_sub_right (Submodule.finrank_mono (sup_le_sup_left (Submodule.map_mono le) W)) _
      have h' := h.trans (hs x (mem_insert_self _ _))
      have dim' := cost E W x
      rw [card_insert_of_notMem hx,Nat.succ_mul]
      omega
    · intro A hA y hy
      rcases mem_insert.mp hy with rfl|mem
      · exact hA.2
      · exact incE A hA.1 y mem

theorem impose_good (U : Space n) (W : Plane n) (m : ℕ) :
    ∃ E : Space n, E ≤ U ∧ finrank F₂ U ≤ finrank F₂ E + n*m ∧
      ∀ A ∈ E, ∀ x ∈ good U W m, A.mulVecLin x ∈ W := by
  obtain ⟨s,sub,sp,li⟩ := exists_linearIndependent F₂ {x | inc U W x ≤ m}
  have bound : s.toFinset.card ≤ n := by
    simpa [Set.toFinset_card,finrank_pi] using li.fintype_card_le_finrank
  obtain ⟨E,le,dim,h⟩ := impose U W s.toFinset (m:=m)
    (fun _ hx => sub (Set.mem_toFinset.mp hx))
  refine ⟨E,le,dim.trans (Nat.add_le_add_left (Nat.mul_le_mul_right m bound) _),?_⟩
  intro A hA x hx
  have hsub : Submodule.span F₂ s ≤ W.comap A.mulVecLin :=
    Submodule.span_le.mpr fun y hy => h A hA y (Set.mem_toFinset.mpr hy)
  rw [sp] at hsub
  exact hsub hx

/-- A compressed subspace with an explicit width budget and an explicit
    loss of dimensions, expressed intrinsically as A K ⊆ W. -/
def Compressed (T : Space n) (width : ℝ) (loss : ℕ) : Prop :=
  ∃ (E : Space n) (W K : Plane n), E ≤ T ∧ finrank F₂ T ≤ finrank F₂ E + loss ∧
    (finrank F₂ W:ℝ) + n - finrank F₂ K ≤ width ∧
    ∀ A ∈ E, ∀ x ∈ K, A.mulVecLin x ∈ W

theorem compress (T : Space n) {C a : ℝ} {m l : ℕ} (hC : 0 ≤ C) (h : n ≤ C*m)
    (err : (n:ℝ) + C*n < l*(a - meanRank T - 1)) :
    Compressed T a (l*n+n*m) := by
  obtain ⟨U,W,hU,dim,width⟩ := history T hC h err
  obtain ⟨E,sub,dim',maps⟩ := impose_good U W m
  exact ⟨E,W,good U W m,sub.trans hU,by omega,by linarith,maps⟩

theorem finite_compression (T : Space n) {m : ℕ} (hm : 0 < m) :
    Compressed T (meanRank T + 2 + (n:ℝ)/m + ((n:ℝ)/m)^2) (2*m*n) := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [show 2*m*n = m*n+n*m by ring]
  apply compress T (C:=(n:ℝ)/m) (by positivity) (div_mul_cancel₀ _ pos.ne').symm.le
  field_simp
  nlinarith

end
end BinaryMM.Compression
