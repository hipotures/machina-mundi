import BinaryMM.Preserve

/-! The projection and its kernel draw on the same active terms. -/
namespace BinaryMM.Koszul
open Matrix Module Finset Compression
open scoped Classical
noncomputable section
variable {d n p : ℕ} {E : Space n}

def pushed (E : Space n) (F : Mat F₂ n) : Space n := E.map (LinearMap.mulRight F₂ F)
def killed (E : Space n) (F : Mat F₂ n) : Space n := E ⊓ LinearMap.ker (LinearMap.mulRight F₂ F)

theorem split_dim (E : Space n) (F : Mat F₂ n) :
    finrank F₂ (pushed E F) + finrank F₂ (killed E F) = finrank F₂ E :=
  rank_restrict E (LinearMap.mulRight F₂ F)

abbrev flatRank (p : ℕ) (E : Space n) (Z : Fin d → Mat F₂ n) :=
  finrank F₂ (LinearMap.range (flatten p E Z))

theorem flat_natural {E E' : Space n} (Z : Fin d → Mat F₂ n) (F : Mat F₂ n)
    (v : Face d p → E) (w : Face d p → E') (h : ∀ S, (w S).val = (v S).val * F)
    (S : Face d (p+1)) :
    flatten p E' Z w S = flatten p E Z v S * F := by
  rw [flatten_apply, flatten_apply,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_assoc]
  unfold readFace
  split
  · rw [h]
  · simp

theorem included {E E' : Space n} (Z : Fin d → Mat F₂ n) (p : ℕ) (h : E' ≤ E) :
    LinearMap.range (flatten p E' Z) ≤ LinearMap.range (flatten p E Z) := by
  rintro _ ⟨v,rfl⟩
  let w := fun S => (⟨(v S).val,h (v S).property⟩ : E)
  refine ⟨w,funext fun S => ?_⟩
  simpa only [Matrix.mul_one] using flat_natural Z 1 v w (by intro; simp [w]) S

/-- Finite additivity inequality used in both parts of Lemma 5. -/
theorem joint (p : ℕ) (E : Space n) (Z : Fin d → Mat F₂ n) (F : Mat F₂ n) :
    flatRank p (pushed E F) Z + flatRank p (killed E F) Z ≤ flatRank p E Z := by
  let L := liftMap (Face d (p+1)) (LinearMap.mulRight F₂ F)
  let R := LinearMap.range (flatten p E Z)
  have project : LinearMap.range (flatten p (pushed E F) Z) ≤ R.map L := by
    rintro _ ⟨w,rfl⟩
    have surj (S : Face d p) : ∃ B : E, (w S).val = B.val * F := by
      obtain ⟨B,hB,e⟩ := (w S).property
      exact ⟨⟨B,hB⟩,e.symm⟩
    choose v hv using surj
    exact ⟨_,LinearMap.mem_range_self (flatten p E Z) v,
      funext fun S => (flat_natural Z F v w hv S).symm⟩
  have inside : LinearMap.range (flatten p (killed E F) Z) ≤ R ⊓ LinearMap.ker L := by
    refine le_inf (included Z p inf_le_left) ?_
    rintro _ ⟨v,rfl⟩
    rw [LinearMap.mem_ker]
    funext S
    have eq (s : Face d p) : ((0 : Face d p → E) s).val = (v s).val * F :=
      Eq.symm (show (v s).val * F = 0 from (v s).property.2)
    have h := flat_natural Z F v (0 : Face d p → E) eq S
    rw [map_zero] at h
    exact h.symm
  exact (Nat.add_le_add (Submodule.finrank_mono project) (Submodule.finrank_mono inside)).trans_eq
    (rank_restrict R L)

theorem joint_bound {ι : Type} [Fintype ι] (g : Restricted E ι)
    (p : ℕ) (Z : Fin d → Mat F₂ n) (F : Mat F₂ n) :
    flatRank p (pushed E F) Z + flatRank p (killed E F) Z ≤
      (activeOn g.left Z).card * (d-1).choose p :=
  (joint p E Z F).trans (flatten_bound g Z p)

end
end BinaryMM.Koszul
