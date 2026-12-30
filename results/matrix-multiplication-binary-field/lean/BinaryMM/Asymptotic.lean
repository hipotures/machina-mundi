import BinaryMM.Formula
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Positivity

/-! Extended nonnegative reals allow the lower limit to be infinite. -/
namespace BinaryMM
open Filter
open scoped ENNReal

noncomputable def lowerLimit (R : Type*) [CommRing R] : ℝ≥0∞ :=
  liminf (fun n : ℕ => ENNReal.ofReal ((rank R n : ℝ) / (n : ℝ)^2)) atTop

def Target (R : Type*) [CommRing R] : Prop :=
  ENNReal.ofReal ((389 : ℝ) / 125) < lowerLimit R

theorem lowerLimit_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    lowerLimit S ≤ lowerLimit R := by
  refine liminf_le_liminf ?_
  filter_upwards with n
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (rank_map φ n)) (sq_nonneg _))

/-- Corollary 2, valid even without a surjectivity hypothesis. -/
theorem transfer {R : Type*} [CommRing R] (φ : R →+* F₂) (h : Target F₂) : Target R :=
  lt_of_lt_of_le h (lowerLimit_map φ)

theorem integer_transfer (h : Target F₂) : Target ℤ :=
  transfer (Int.castRingHom F₂) h

/-- A uniform strict margin is sufficient, including in the divergent case. -/
theorem of_margin {R : Type*} [CommRing R] {c : ℝ} (hc : 389/125 < c)
    (bound : ∀ᶠ n : ℕ in atTop, ∀ r, Formula R n r → c * (n:ℝ)^2 ≤ r) :
    Target R := by
  have pos : 0 < c := lt_trans (by positivity) hc
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff pos).mpr hc) ?_
  unfold lowerLimit
  refine le_liminf_of_le (h := ?_)
  filter_upwards [bound, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨f⟩ := minimal R n
  have hn0 : 0 < n := hn1
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)).mpr (hn _ f))

end BinaryMM
