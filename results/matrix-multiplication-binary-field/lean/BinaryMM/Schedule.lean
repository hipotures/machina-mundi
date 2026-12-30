import BinaryMM.Stable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Sample count and codimension penalty for the support selection. -/
namespace BinaryMM.Stable
open Module Matrix Finset Compression Filter Topology
open scoped Classical BigOperators
noncomputable section

def size (n : ℕ) := Nat.log 2 n.sqrt
def penalty (n : ℕ) := min (Real.sqrt (size n)) ((n:ℝ)^(1/6:ℝ))

theorem size_top : Tendsto size atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2^b*2^b)] with n hn
  have h := Nat.le_sqrt.mpr hn
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 2)
    (ne_of_gt ((by positivity : 0 < 2^b).trans_le h))).mpr h

theorem size_bound {n : ℕ} (h : 1 ≤ n) : 2^size n ≤ n.sqrt :=
  Nat.pow_log_le_self _ (ne_of_gt (show 1 ≤ n.sqrt from Nat.le_sqrt.mpr h))

theorem penalty_top : Tendsto penalty atTop atTop := by
  have A := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp size_top)
  have B := (tendsto_rpow_atTop (show (0:ℝ) < 1/6 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply tendsto_atTop.2
  intro b
  filter_upwards [A.eventually (eventually_ge_atTop b),B.eventually (eventually_ge_atTop b)]
    with n hn hm using le_min hn hm

theorem penalty_nn (n : ℕ) : 0 ≤ penalty n := by unfold penalty; positivity

theorem penalty_size (n : ℕ) : (penalty n)^2 ≤ size n := by
  have e := pow_le_pow_left₀ (penalty_nn n) (min_le_left _ _) 2
  rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at e

theorem penalty_power (n : ℕ) : (penalty n)^2*(n:ℝ)^(2/3:ℝ) ≤ n := by
  have e := pow_le_pow_left₀ (penalty_nn n) (min_le_right _ _) 2
  by_cases hn : n=0
  · subst n; norm_num [Real.zero_rpow]
  have pos : 0 < (n:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))).trans_eq ?_
  rw [← Real.rpow_mul_natCast pos.le,← Real.rpow_add pos]
  norm_num

end
end BinaryMM.Stable
