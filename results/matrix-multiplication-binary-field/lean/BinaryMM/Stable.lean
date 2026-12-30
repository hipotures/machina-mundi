import BinaryMM.Selection

/-! Lemma 6 with an explicit tradeoff. No padded concatenations are
    required. The width of a tuple is measured by the sum of its images. -/
namespace BinaryMM.Stable
open Module Matrix Finset Compression
open scoped Classical BigOperators
noncomputable section

variable {n d : ℕ} {G : Space n} {W V : Plane n} {c : ℝ}

def images (z : Fin d → G) : Plane n :=
  ⨆ j, LinearMap.range (z j).val.mulVecLin

def coimages (z : Fin d → G) : Plane n :=
  ⨆ j, LinearMap.range (z j).valᵀ.mulVecLin

def sampleWidth (d : ℕ) (G : Space n) : ℝ :=
  𝔼 z : Fin d → G, (finrank F₂ (images z):ℝ)

def sampleRows (d : ℕ) (G : Space n) : ℝ :=
  𝔼 z : Fin d → G, (finrank F₂ (coimages z):ℝ)

theorem sample_cost (Q : Plane n → Space n) (K : (Fin d → G) → Plane n)
    (mem : ∀ z i, (z i).val ∈ Q (K z)) :
    ((finrank F₂ G:ℝ) - 𝔼 z, (finrank F₂ ↥(G ⊓ Q (K z)):ℝ)) * d ≤ (n:ℝ)^2 := by
  let P (A : Plane n) := (Q A).comap G.subtype
  have eq (A : Plane n) : finrank F₂ (P A) = finrank F₂ ↥(G ⊓ Q A) := by
    have e := (Submodule.equivMapOfInjective G.subtype G.subtype_injective (P A)).finrank_eq
    unfold P at *
    rw [Submodule.map_comap_subtype] at e
    exact e
  have h := mean_cost P K (fun z i => mem z i)
  simp_rw [eq] at h
  exact h

theorem sample_gap (hc : 0 ≤ c) (opt : Optimal c G W V) (incl : G ≤ columns W ⊔ rows V)
    (Q : Plane n → Space n) (K : (Fin d → G) → Plane n)
    (mem : ∀ z i, (z i).val ∈ Q (K z)) (a : ℕ)
    (gain : ∀ H : Plane n, a + finrank F₂ (colSpan (G ⊓ Q H)) +
      finrank F₂ (rowSpan (G ⊓ Q H)) ≤
      finrank F₂ H + finrank F₂ (colSpan G) + finrank F₂ (rowSpan G)) :
    (n:ℝ)*((a:ℝ) - 𝔼 z, (finrank F₂ (K z):ℝ))*d ≤ c*(n:ℝ)^2 := by
  have step (z : Fin d → G) :
      (n:ℝ)*((a:ℝ) - finrank F₂ (K z)) ≤
      c*((finrank F₂ G:ℝ) - finrank F₂ ↥(G ⊓ Q (K z))) := by
    have e := opt _ W V (show G ⊓ Q (K z) ≤ G from inf_le_left) (inf_le_left.trans incl)
    have h : (a:ℝ) + finrank F₂ (colSpan (G ⊓ Q (K z))) +
        finrank F₂ (rowSpan (G ⊓ Q (K z))) ≤
        (finrank F₂ (K z):ℝ) + finrank F₂ (colSpan G) + finrank F₂ (rowSpan G) := by
      exact_mod_cast gain (K z)
    unfold score at e
    linarith only [e,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)]
  have he := expect_le_expect (s:=univ) (fun z _ => step z)
  rw [← mul_expect,← mul_expect,expect_sub_distrib,expect_sub_distrib,
    Fintype.expect_const,Fintype.expect_const] at he
  exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg d)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (sample_cost Q K mem) hc)

theorem col_gap (hc : 0 ≤ c) (opt : Optimal c G W V) (incl : G ≤ columns W ⊔ rows V) (d : ℕ) :
    (n:ℝ)*((finrank F₂ (colSpan G):ℝ) - sampleWidth d G)*d ≤ c*(n:ℝ)^2 := by
  apply sample_gap hc opt incl columns images
  · intro z i v
    exact (le_iSup (fun j => LinearMap.range (z j).val.mulVecLin) i)
      (LinearMap.mem_range_self _ v)
  intro H
  have h₁ := Submodule.finrank_mono (cols_le (show G ⊓ columns H ≤ columns H from inf_le_right))
  have h₂ := Submodule.finrank_mono (rows_le (show G ⊓ columns H ≤ rows (rowSpan G) from
    fun _ h => row_mem h.1))
  omega

theorem row_gap (hc : 0 ≤ c) (opt : Optimal c G W V) (incl : G ≤ columns W ⊔ rows V) (d : ℕ) :
    (n:ℝ)*((finrank F₂ (rowSpan G):ℝ) - sampleRows d G)*d ≤ c*(n:ℝ)^2 := by
  apply sample_gap hc opt incl rows coimages
  · intro z i v
    exact (le_iSup (fun j => LinearMap.range (z j).valᵀ.mulVecLin) i)
      (LinearMap.mem_range_self _ v)
  intro H
  have h₁ := Submodule.finrank_mono (rows_le (show G ⊓ rows H ≤ rows H from inf_le_right))
  have h₂ := Submodule.finrank_mono (cols_le (show G ⊓ rows H ≤ columns (colSpan G) from
    fun _ h => col_mem h.1))
  omega

end
end BinaryMM.Stable
