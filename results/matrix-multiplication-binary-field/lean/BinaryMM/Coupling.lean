import BinaryMM.Height

namespace BinaryMM.Check

/-- Scaled form of the three conclusions of the two-kernel lemma.
    L = k+t and g+y = 1-a, both in units of S. -/
structure KernelData (L g y c γ γd : ℝ) : Prop where
  y0 : 0 ≤ y
  g0 : 0 ≤ g
  c0 : 0 ≤ c
  c1 : c ≤ S
  γ0 : 0 ≤ γ
  support : 0 < y → c*c+y*S ≤ (L+g)*c
  cross : 0 < y → (S-c)*γd ≤ S*(L-y-S*y/(g+y))
  weight : y*S ≤ γ*max (g+y) (L-y)

theorem KernelData.amgm {L g y c γ γd B G : ℝ} (a : KernelData L g y c γ γd)
    (hL : L ≤ B) (hg : g ≤ G) : 4*y*S ≤ (B+G)^2 := by
  rcases a.y0.eq_or_lt with h|h
  · rw [← h, mul_zero, zero_mul]; exact sq_nonneg _
  have s := (a.support h).trans (mul_le_mul_of_nonneg_right (add_le_add hL hg) a.c0)
  nlinarith only [s, sq_nonneg (2*c-(B+G))]

theorem KernelData.cap {L g y c γ γd : ℝ} {B G : ℤ} (a : KernelData L g y c γ γd)
    (hL : L ≤ B) (hg : g ≤ G) : y ≤ (up ((B+G)^2) (4*scale) : ℝ) := by
  have h := a.amgm hL hg
  have z := ceil_ge ((B+G)^2) (4*scale) (by unfold scale; decide)
  push_cast at z
  apply le_of_mul_le_mul_right _ S_pos
  unfold S at *
  linarith only [h,z]

theorem KernelData.coupled_ok {L g y c γ γd L' g' y' c' : ℝ} {Y O G G' B U : ℤ}
    (a : KernelData L g y c γ γd) (b : KernelData L' g' y' c' γd γ)
    (hY : (Y:ℝ) ≤ y) (hO : (O:ℝ) ≤ y') (y0 : 0 ≤ Y)
    (hG : g ≤ G) (hG' : g' ≤ G') (hB : L ≤ B) (hB' : L' ≤ B)
    (hU : g'+y' ≤ S-U) :
    coupled Y O G G' B U = true := by
  let C := min scale (root 1 (-B-G) (scale*Y))
  let D := max (B-O) (min (scale-U) (G'+up ((B+G')^2) (4*scale)))
  let H := B-Y-Y*scale/(G+Y)
  by_cases z : Y = 0
  · simp [coupled,z]
  have yp : 0 < (Y:ℝ) := Int.cast_pos.mpr (lt_of_le_of_ne y0 (Ne.symm z))
  have sp := S_pos
  have yp' := yp.trans_le hY
  have cs : c ≤ (C:ℝ) := by
    unfold C
    rw [Int.cast_min]
    apply le_min a.c1
    apply le_of_lt
    apply root_upper _ _ _ (by decide)
    push_cast
    have e := (a.support yp').trans (mul_le_mul_of_nonneg_right (add_le_add hB hG) a.c0)
    unfold S at *
    linarith only [e,mul_le_mul_of_nonneg_right hY sp.le]
  have cn : ¬ C < 0 := not_lt.mpr (by exact_mod_cast (a.c0.trans cs))
  have cp : (C:ℝ) ≤ S := Int.cast_le.mpr (min_le_left _ _)
  have Dbound : max (g'+y') (L'-y') ≤ (D:ℝ) := by
    unfold D
    rw [Int.cast_max,Int.cast_min,Int.cast_add,Int.cast_sub,Int.cast_sub]
    apply max_le
    · exact le_max_of_le_right (le_min hU (add_le_add hG' (b.cap hB' hG')))
    · exact le_max_of_le_left (sub_le_sub hB' hO)
  have gy : 0 < G+Y := by
    have : 0 ≤ G := by exact_mod_cast (a.g0.trans hG)
    omega
  have Hbound : L-y-S*y/(g+y) ≤ (H:ℝ) := by
    have e := floor_le (Y*scale) (G+Y) gy
    rw [Int.cast_mul,Int.cast_add] at e
    unfold H
    rw [Int.cast_sub,Int.cast_sub]
    apply sub_le_sub (sub_le_sub hB hY)
    have g1 : 0 < (G:ℝ)+Y := by linarith [a.g0]
    have g2 : 0 < g+y := by linarith [a.g0]
    refine le_trans ((le_div_iff₀ g1).mpr e) ?_
    apply (div_le_div_iff₀ g1 g2).mpr
    have mn := mul_le_mul hY hG a.g0 a.y0
    unfold S at *
    linear_combination (scale:ℝ)*mn
  have lhs : (O:ℝ)*S ≤ γd*(D:ℝ) :=
    (mul_le_mul_of_nonneg_right hO sp.le).trans
      (b.weight.trans (mul_le_mul_of_nonneg_left Dbound b.γ0))
  have rhs : (S-C)*γd ≤ S*(H:ℝ) :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left cs S) b.γ0).trans
      ((a.cross yp').trans (mul_le_mul_of_nonneg_left Hbound sp.le))
  change (if Y = 0 then true else if C < 0 then false else
    if D ≤ 0 ∨ G+Y ≤ 0 then true else decide ((scale-C)*O ≤ H*D)) = true
  rw [ite_eq_right z, ite_eq_right cn]
  split
  · rfl
  · rename_i h
    have dp : 0 < (D:ℝ) := Int.cast_pos.mpr (by omega)
    have h' : (S-C)*(O:ℝ) ≤ (H:ℝ)*D := by
      have sc := sub_nonneg.mpr cp
      apply le_of_mul_le_mul_left _ sp
      linear_combination (S-C)*lhs + (D:ℝ)*rhs
    apply decide_eq_true
    unfold S at h'
    exact_mod_cast h'

end BinaryMM.Check
