import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The limiting scalar argument in Section 6, after passing to a subsequence.
    All inequalities are written with their denominators cleared. -/
namespace BinaryMM.Scalar

/-- A tangent bound for the function z/(1+z) in (4.2). -/
private theorem tangent {p t A d : ℝ} (hp : 0 ≤ p) (hA : 0 ≤ A)
    (ht : (1+p)*t ≤ A*p) :
    (1+d)^2 * t ≤ A * (p+d^2) := by
  apply le_of_mul_le_mul_left _ (show 0 < 1+p by linarith)
  have h := mul_nonneg hA (sq_nonneg (p-d))
  linear_combination (1+d)^2 * ht + h

/-- The two support bounds and both kernel cuts force equality of
    the supports with the whole space at R = 3. -/
theorem rigidity {p q t u h : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hh : 0 ≤ h)
    (slice : 1/2 ≤ t+u)
    (ht : (1+p)*t ≤ (1/2+h)*p) (hu : (1+q)*u ≤ (1/2+h)*q)
    (left : (2-p)*h ≤ (1-p)*(1-q+(t+u-1/2)))
    (right : (2-q)*h ≤ (1-q)*(1-p+(t+u-1/2))) :
    p = 1 ∧ q = 1 ∧ h = 0 ∧ t = 1/4 ∧ u = 1/4 := by
  let L := (2-p-q)/2
  let β := t+u-1/2
  have hL : 0 ≤ L := by unfold L; linarith
  have htL : L ≤ 1 := by unfold L; linarith
  have hβ : 0 ≤ β := sub_nonneg.mpr slice
  have h1 : (1+L)*h ≤ L^2 + L*β := by
    unfold L β
    linear_combination left/2 + right/2 + sq_nonneg (p-q)/4
  have h2 : (2-L)*(1/2+β) ≤ 2*(1-L)*(1/2+h) := by
    have hA : 0 ≤ 1/2+h := by linarith
    have hl := tangent (d:=1-L) hp hA ht
    have hr := tangent (d:=1-L) hq hA hu
    apply le_of_mul_le_mul_left _ (show 0 < 2-L by linarith)
    unfold β L at *
    linear_combination hl + hr
  have h3 : L*(1-3*L+4*L^2)/2 + β*(2-L+L^2) ≤ 0 := by
    have hz : 0 ≤ 1-L := by linarith
    linear_combination (2*(1-L))*h1 + (1+L)*h2
  have h4 : 0 ≤ β*(2-L+L^2) := mul_nonneg hβ (by nlinarith)
  have h5 : 0 < 1-3*L+4*L^2 := by nlinarith [sq_nonneg (8*L-3)]
  have lzero : L = 0 := by
    by_contra! hne
    have := mul_pos (lt_of_le_of_ne hL (Ne.symm hne)) h5
    linarith
  have ep : p = 1 := by unfold L at lzero; linarith
  have eq : q = 1 := by unfold L at lzero; linarith
  subst p q
  have eh : h = 0 := by linarith
  subst h
  exact ⟨rfl,rfl,rfl,by linarith,by linarith⟩

/-- Only the small-r branch of the first orientation of (6.4) is needed here. -/
theorem exclude_three {p q t u h h' g w y r b x z : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hh : 0 ≤ h)
    (slice : 1/2 ≤ t+u)
    (ht : (1+p)*t ≤ (1/2+h)*p) (hu : (1+q)*u ≤ (1/2+h)*q)
    (left : (2-p)*h ≤ (1-p)*(1-q+(t+u-1/2)))
    (right : (2-q)*h ≤ (1-q)*(1-p+(t+u-1/2)))
    (hsub : h ≤ h') (hk : h' ≤ 1-p)
    (hg : 0 ≤ g) (hw : 0 ≤ w) (proj : g = w-y)
    (hy : (1+w)*y ≤ (1/2+t)*w)
    (short : r = 1/2-g+h'-t) (rank : t ≤ p*r)
    (other : b = p+r-(1-w))
    (hx : 0 ≤ x) (hz : 0 ≤ z) (width : x+z ≤ (p+r)/2)
    (strip : r^2 ≤ t → t ≤ r*x ∨
      t*r*(t/r+r-b-(x+z)) ≤ r*(r*(t+r)-t)*x) : False := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := rigidity hp hp1 hq hq1 hh slice ht hu left right
  have eh : h' = 0 := by linarith
  have eg : g = 0 := by linarith
  have er : r = 1/4 := by linarith
  have ew : w = 0 := by
    rw [eg] at proj
    have : y = w := by linarith
    rw [this] at hy; nlinarith
  have eb : b = 1/4 := by linarith
  rw [er,eb] at strip
  rw [er] at width
  rcases strip (by norm_num) with h | h <;> norm_num at h <;> linarith

end BinaryMM.Scalar
