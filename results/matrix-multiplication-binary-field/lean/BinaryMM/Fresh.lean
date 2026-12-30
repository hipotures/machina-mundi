import BinaryMM.Height

/-! Section 7.1. The two affine inequalities below are equivalent to
    using the positive part in (7.1). All variables have scale S. -/
namespace BinaryMM.Check

def FreshData (t r m top x : ℝ) : Prop :=
  r*(t+r) ≤ t*S → ∃ d l : ℝ, 0 < d ∧ d ≤ S ∧ t*S ≤ r*d ∧
    (t*S-r*x)*(S+d) ≤ l*d*S ∧ d+x+l ≤ top ∧ (S-d)*(l-m) ≤ m*(top-d-x-l)

private theorem fresh_zero {t m d top : ℝ} (h : 0 ≤ 2*m-t)
    (bound : (2*m-t)*d^2 + t*(S+m)*S ≤ m*d*(top+S-t)) :
    4*t*(m+S)*(2*m-t)*S ≤ (top+S-t)^2*m*m := by
  have sq := sq_nonneg (2*(2*m-t)*d-m*(top+S-t))
  linear_combination 4*(2*m-t)*bound + sq

private theorem fresh_bend {t r m d top : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hd : 0 < d) (hD : t*S ≤ r*d) (hm : m ≤ 4*t)
    (e : t*S*(S+d)-d*S*m ≤ r*(S+d)*(top-d-m)) :
    2*t*S*(t+r)+m*r*(t+r)-m*t*S ≤ top*r*(t+r) := by
  have sp := S_pos
  have am : 0 ≤ (S+d)*(t+r)-S*m := by
    apply nonneg_of_mul_nonneg_left _ hr
    have := mul_nonneg (sub_nonneg.mpr hD) (show 0 ≤ t+r by linarith)
    linear_combination this + S*sq_nonneg (t-r) + (r*S)*hm
  have pos := mul_nonneg (sub_nonneg.mpr hD) am
  apply le_of_mul_le_mul_left _ (show 0 < S+d by positivity)
  linear_combination (t+r)*e + pos

private theorem fresh_cases {t r m d x l top : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hd : 0 < d) (hd' : d ≤ S) (hx : 0 ≤ x)
    (hD : t*S ≤ r*d) (hm0 : t ≤ m) (hm : m ≤ 4*t) (slope : r*(t+r) ≤ t*S)
    (cost : (t*S-r*x)*(S+d) ≤ l*d*S) (top1 : d+x+l ≤ top)
    (top2 : (S-d)*(l-m) ≤ m*(top-d-x-l)) :
    4*t*(m+S)*(2*m-t)*S ≤ (top+S-t)^2*m*m ∨
    2*t*S*(t+r)+m*r*(t+r)-m*t*S ≤ top*r*(t+r) := by
  have sp := S_pos
  have mp : 0 < m := ht.trans_le hm0
  have diff : 0 ≤ S-d := sub_nonneg.mpr hd'
  have zz : r*(S+d) ≤ d*S := by
    have rs : 0 ≤ S-r := by
      apply nonneg_of_mul_nonneg_left _ ht
      nlinarith only [slope,sq_nonneg r]
    apply le_of_mul_le_mul_left _ hr
    linear_combination S*slope + (S-r)*hD
  rcases le_or_gt (r*(S+d)*(m+S-d)) (d*S*m) with cond|cond
  · left
    apply fresh_zero (d:=d) (by linarith : 0 ≤ 2*m-t)
    apply le_of_mul_le_mul_left _ sp
    have nn : 0 ≤ m+S-d := by linarith
    linear_combination (d*S)*top2 + (m+S-d)*cost + x*cond
  · right
    apply fresh_bend ht hr hd hD hm
    have p : 0 < S-d := by
      by_contra! h
      have eq : S=d := by linarith
      rw [← eq, show m+S-S = m by ring] at cond
      rw [← eq] at zz
      exact cond.not_ge (mul_le_mul_of_nonneg_right zz mp.le)
    apply le_of_mul_le_mul_left _ p
    have mul1 := sub_nonneg.mpr cond.le
    have mul2 := sub_nonneg.mpr zz
    linear_combination (r*(S+d)*(m+S-d)-d*S*m)*top1 +
      (d*S-r*(S+d))*top2 + (S-d)*cost

theorem fresh_ok {t r m top : ℤ} {T R M L x : ℝ} (a : FreshData T R M L x)
    (ht : 0 < t) (ht' : (t:ℝ) ≤ T) (hr : 0 < R) (hr' : R ≤ r)
    (hx : 0 ≤ x) (hm0 : T ≤ M) (hm' : M ≤ m) (hl : L ≤ top) :
    fresh t r m top = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨step,m4,zero,bend⟩ := of_decide_eq_true h
  have sp := S_pos
  have t0 : 0 < (t:ℝ) := Int.cast_pos.mpr ht
  have r0 := hr.trans_le hr'
  have step' : (r:ℝ)*(t+r) ≤ (t:ℝ)*S := by unfold S; exact_mod_cast step
  have rs : 0 ≤ S-r := by
    apply nonneg_of_mul_nonneg_left _ t0
    nlinarith only [step',sq_nonneg (r:ℝ)]
  have stepT : R*(T+R) ≤ T*S := by
    have e := mul_le_mul hr' (add_le_add_right hr' T) (by linarith) r0.le
    linarith only [e,step',mul_nonneg (sub_nonneg.mpr ht') rs]
  obtain ⟨d,l,hd,hd',hdR,cost,left,right⟩ := a stepT
  have hdR' : (t:ℝ)*S ≤ r*d :=
    (mul_le_mul_of_nonneg_right ht' sp.le).trans (hdR.trans (mul_le_mul_of_nonneg_right hr' hd.le))
  have cost' : ((t:ℝ)*S-r*x)*(S+d) ≤ l*d*S := by
    refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub ?_ ?_) (by positivity)) cost
    · exact mul_le_mul_of_nonneg_right ht' sp.le
    · exact mul_le_mul_of_nonneg_right hr' hx
  have right' : (S-d)*(l-m) ≤ (m:ℝ)*(top-d-x-l) := by
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hm' _) (sub_nonneg.mpr hd')).trans
      (right.trans (mul_le_mul hm' (by linarith) (by linarith) (by linarith)))
  have m4' : (m:ℝ) ≤ 4*t := by exact_mod_cast m4
  rcases fresh_cases t0 r0 hd hd' hx hdR' (ht'.trans (hm0.trans hm')) m4' step'
    cost' (left.trans hl) right' with h0|hb
  · apply zero.not_ge
    unfold S at h0
    exact_mod_cast h0
  · have ri : 0 < r := Int.cast_pos (R:=ℝ) |>.mp r0
    have f := floor_le (t*scale) r ri
    have e := ceil_ge (m*t*scale) (r*(t+r)) (by positivity)
    have h' : (top:ℝ) < 2*((t*scale/r:ℤ):ℝ)+m-(up (m*t*scale) (r*(t+r)):ℝ) := by
      exact_mod_cast bend
    rw [Int.cast_mul] at f
    rw [Int.cast_mul,Int.cast_mul,Int.cast_mul,Int.cast_add] at e
    unfold S at hb
    have ps : 0 < (t:ℝ)+r := by linarith
    linarith only [hb,e,mul_lt_mul_of_pos_right h' (mul_pos r0 ps),
      mul_le_mul_of_nonneg_right f ps.le]

end BinaryMM.Check
