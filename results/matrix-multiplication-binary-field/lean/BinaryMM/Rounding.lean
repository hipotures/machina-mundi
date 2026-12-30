import BinaryMM.Coverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Rounding facts for the scaled integer tests in the finite verification. -/
namespace BinaryMM.Check

theorem floor_le (a b : ℤ) (hb : 0 < b) : ((a/b : ℤ) : ℝ) * b ≤ a := by
  exact_mod_cast Int.ediv_mul_le a (ne_of_gt hb)

theorem ceil_ge (a b : ℤ) (hb : 0 < b) : (a : ℝ) ≤ (up a b : ℝ) * b := by
  have := floor_le (-a) b hb
  push_cast at this
  unfold up
  push_cast
  linarith

theorem floor_step (a b : ℤ) (hb : 0 < b) :
    (a : ℝ)+1 ≤ (((a/b : ℤ) : ℝ)+1)*b := by
  have h := Int.emod_lt_of_pos a hb
  have hm := Int.emod_add_mul_ediv a b
  have rel : a+1 ≤ (a/b+1)*b := by
    rw [Int.add_mul,Int.one_mul,Int.mul_comm (a/b)]
    omega
  exact_mod_cast rel

theorem sqrt_round (a : ℤ) (ha : 0 ≤ a) :
    0 ≤ (isqrt a : ℝ) ∧ (isqrt a : ℝ)^2 ≤ a ∧ (a : ℝ) < ((isqrt a : ℝ)+1)^2 := by
  have he : a = (a.toNat : ℤ) := (Int.toNat_of_nonneg ha).symm
  have low := Nat.sqrt_le a.toNat
  have high := Nat.lt_succ_sqrt a.toNat
  unfold isqrt
  rw [floorRoot_eq]
  have hl : (a.toNat.sqrt : ℝ)^2 ≤ (a.toNat : ℝ) := by
    rw [pow_two]
    exact_mod_cast low
  have hh : (a.toNat : ℝ) < ((a.toNat.sqrt : ℝ)+1)^2 := by
    rw [pow_two]
    exact_mod_cast high
  have e : (a : ℝ) = (a.toNat : ℝ) := by exact_mod_cast he
  exact ⟨Int.cast_nonneg (Int.natCast_nonneg _),hl.trans_eq e.symm,e.trans_lt hh⟩

/-- No floating-point roots. This includes negative b and the double-root case. -/
theorem root_upper (a b c : ℤ) (ha : 0 < a) {x : ℝ}
    (hx : (a : ℝ)*x^2 + b*x + c ≤ 0) : x < (root a b c : ℝ) := by
  let d := b*b-4*a*c
  have pos : 0 < (a : ℝ) := by exact_mod_cast ha
  have hd : (2*(a : ℝ)*x+b)^2 ≤ (d : ℝ) := by
    unfold d
    push_cast
    linear_combination 4*(a : ℝ)*hx
  have hd0 : 0 ≤ d := by
    have := (sq_nonneg _).trans hd
    exact_mod_cast this
  have sq := sqrt_round d hd0
  have est : 2*(a : ℝ)*x + b < (isqrt d : ℝ) + 1 := by
    nlinarith [sq.1,hd.trans_lt sq.2.2]
  have step := floor_step (-b+isqrt d) (2*a) (by omega)
  rw [root, ite_eq_right (not_lt.mpr hd0)]
  change x < (((-b+isqrt d)/(2*a)+1 : ℤ) : ℝ)
  push_cast at step ⊢
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(a : ℝ) by positivity)
  linarith

end BinaryMM.Check
