import BinaryMM.Local

/-! The limiting real inequalities, written without any integer rounding.
The variable k is R/2 - 1. The effects of projection are recorded for
both orientations; x and z refer to the larger of T and D. -/

namespace BinaryMM
open Check

/-- Constraints for a projection. The quantity g+t+r-k is h′ by (5.2),
    and k+h-t-r is δ. The final field is (5.3) with the denominator cleared. -/
structure Projection (k h t p r u : ℝ) (s : Side) : Prop where
  dims : t ≤ s.a ∧ s.a ≤ 1 ∧ 0 ≤ s.g ∧ 0 ≤ s.y ∧ s.a+s.g+s.y = 1
  cost : (1+s.g+s.y)*s.y ≤ (k+t)*(s.g+s.y)
  ranks : 0 ≤ r ∧ t ≤ p*r ∧ t ≤ s.a*(p+r-s.a)
  removed : t+r ≤ k+h
  hp : s.g+t+r-k ≤ 1-p
  reuse : (s.g+t+r-k)*(k+h-u) ≤ (1-p)*((k+h-u)-max 0 (u-(k+h-t-r)))

/-- The three constraints on the two kernels of Section 7.2. -/
structure Kernels (k t : ℝ) (s d : Side) : Prop where
  dims : 0 ≤ s.c ∧ s.c ≤ 1 ∧ 0 ≤ s.γ
  support : 0 < s.y → s.c^2+s.y ≤ (k+t+s.g)*s.c
  cross : 0 < s.y → (1-s.c)*d.γ ≤ k+t-s.y-s.y/(s.g+s.y)
  weight : s.y ≤ s.γ*max (s.g+s.y) (k+t-s.y)

/-- In (6.4) one may take d to minimize d + t/d for d ≥ t/i. -/
def Strip (t i j w ξ : ℝ) : Prop :=
  0 < i ∧ 0 ≤ ξ ∧ ξ ≤ i ∧
  (t ≤ i*ξ ∨ ∃ d : ℝ, 0 < d ∧ t ≤ i*d ∧ (d+t/d-j-w)*t ≤ (i*(t+i)-t)*ξ)

/-- Equation (7.1) with l and its positive part written as inequalities. -/
def Fresh (t r m top x : ℝ) : Prop :=
  r*(t+r) ≤ t → ∃ d l : ℝ, 0 < d ∧ d ≤ 1 ∧ t ≤ r*d ∧
    (t-r*x)*(1+d) ≤ l*d ∧ d+x+l ≤ top ∧ (1-d)*(l-m) ≤ m*(top-d-x-l)

/-- The scalar part of the proof. None of the hypotheses concern the
    certificate, grid cells or the behavior of a program. -/
structure Limits (k t u p q h r rd x z : ℝ) (s d : Side) : Prop where
  dims : 0 ≤ k ∧ 0 ≤ u ∧ u ≤ t ∧ t ≤ p ∧ u ≤ q ∧ p ≤ 1 ∧ q ≤ 1
  ker : 0 ≤ h ∧ h ≤ 1-p ∧ h ≤ 1-q
  slice : 1 ≤ k+t+u
  support : (1+p)*t ≤ p*(k+h) ∧ (1+q)*u ≤ q*(k+h)
  cutP : (2-p)*h ≤ (1-p)*(k+t+u-q)
  cutQ : (2-q)*h ≤ (1-q)*(k+t+u-p)
  proj : Projection k h t p r u s
  dual : Projection k h u q rd t d
  kernel : Kernels k t s d
  kernelD : Kernels k u d s
  strips : x ≤ p ∧ z ≤ s.a ∧ x+z ≤ (p+r)/2 ∧ t ≤ s.a*x+p*z-x*z
  col : Strip t r (p+r-s.a) (x+z) x
  row : Strip t (p+r-s.a) r (x+z) z
  fresh : Fresh t r (k+h-u) (k+s.y+(p+r)/2) x

noncomputable def scaledSide (s : Side) : Side :=
  ⟨S*s.a,S*s.g,S*s.y,S*s.c,S*s.γ⟩

private theorem scale_proj {k h t p r u : ℝ} {s : Side}
    (a : Projection k h t p r u s) (h1 : p ≤ 1)
    (hs : 1 ≤ k+t+u) (hu : 2*u ≤ k+h) :
    Project (S*k) (S*h) (S*k+S*h-S*u) (S*t) (S*p) (S*r) (scaledSide s) := by
  obtain ⟨ae,af,g0,y0,eq⟩ := a.dims
  have sp := S_pos
  have aux : r+1-2*k-h ≤ max 0 (u-(k+h-t-r)) :=
    le_max_of_le_right (by linarith)
  have he := mul_le_mul_of_nonneg_left aux (sub_nonneg.mpr h1)
  constructor <;> try simp only [scaledSide]
  · linear_combination S*eq
  · exact mul_le_mul_of_nonneg_left ae sp.le
  · linear_combination S*af
  · linear_combination S^2*a.ranks.2.2
  · exact mul_nonneg sp.le g0
  · exact mul_nonneg sp.le y0
  · linear_combination S^2*a.cost
  · have m : r+1-2*k-h ≤ k+h-u := by linarith only [hu, hs, a.removed]
    linear_combination S*m
  · linear_combination S*a.hp
  · linear_combination S^2*a.reuse + S^2*he

private theorem scale_kern {k t : ℝ} {s d : Side}
    (a : Kernels k t s d) (g0 : 0 ≤ s.g) (y0 : 0 ≤ s.y) :
    KernelData (S*k+S*t) (S*s.g) (S*s.y) (S*s.c) (S*s.γ) (S*d.γ) := by
  obtain ⟨cl,ch,gn⟩ := a.dims
  have sp := S_pos
  refine ⟨by positivity,by positivity,by positivity,?_,by positivity,?_,?_,?_⟩
  · linear_combination S*ch
  · intro h
    have y := pos_of_mul_pos_right h sp.le
    linear_combination S^2*a.support y
  · intro h
    have y := pos_of_mul_pos_right h sp.le
    rw [show S*(S*s.y)/(S*s.g+S*s.y) = S*(s.y/(s.g+s.y)) by
      rw [← mul_add, mul_div_mul_left _ _ sp.ne',mul_div_assoc]]
    linear_combination S^2*a.cross y
  · rw [← mul_add,← mul_add,← mul_sub,← mul_max_of_nonneg _ _ sp.le]
    linear_combination S^2*a.weight

private theorem scale_strip {t i j w ξ : ℝ} (a : Strip t i j w ξ) :
    StripData (S*t) (S*i) (S*j) (S*w) (S*ξ) := by
  have sp := S_pos
  obtain ⟨hi,hx,hxi,h⟩ := a
  refine ⟨by positivity,by positivity,mul_le_mul_of_nonneg_left hxi sp.le,?_⟩
  rcases h with e|⟨d,hd,td,l⟩
  · left; linear_combination S^2*e
  right
  refine ⟨S*d,by positivity,?_,?_⟩
  · linear_combination S^2*td
  · rw [show S*t*S/(S*d) = S*(t/d) by
      rw [mul_comm (S*t),mul_div_mul_left _ _ sp.ne',mul_div_assoc]]
    linear_combination S^3*l

private theorem scale_fresh {t r m w x : ℝ} (a : Fresh t r m w x) :
    FreshData (S*t) (S*r) (S*m) (S*w) (S*x) := by
  have sp := S_pos
  intro h
  have step : r*(t+r) ≤ t := by
    apply le_of_mul_le_mul_left _ (pow_pos sp 2)
    linear_combination h
  obtain ⟨d,l,hd,hd',e,f,g,j⟩ := a step
  refine ⟨S*d,S*l,by positivity,?_,?_,?_,?_,?_⟩
  · linear_combination S*hd'
  · linear_combination S^2*e
  · linear_combination S^3*f
  · linear_combination S*g
  · linear_combination S^2*j

theorem Limits.scale_data {k t u p q h r rd x z : ℝ} {s d : Side}
    (a : Limits k t u p q h r rd x z s d) (hk : k ≤ 139/250) :
    ScalarData ⟨S*t,S*p,S*r,S*h⟩ (S*k) (S*u) (S*q) (S*rd)
      (scaledSide s) (scaledSide d) (S*x) (S*z) := by
  obtain ⟨k0,u0,ut,tp,uq,p1,q1⟩ := a.dims
  obtain ⟨h0,hp,hq⟩ := a.ker
  obtain ⟨ht,hu⟩ := a.support
  obtain ⟨ar,pr,ab⟩ := a.proj.ranks
  obtain ⟨dr,qr,_⟩ := a.dual.ranks
  obtain ⟨_,af,g0,y0,_⟩ := a.proj.dims
  obtain ⟨_,_,gd,yd,_⟩ := a.dual.dims
  obtain ⟨xp,za,xz,rect⟩ := a.strips
  have sp := S_pos
  have half : 2*t ≤ k+h := by
    have e := mul_nonneg (sub_nonneg.mpr p1) (show 0 ≤ k+h-t by linarith [a.proj.removed])
    linarith only [e,ht]
  have big : SliceData ⟨S*t,S*p,S*r,S*h⟩ (S*k) (S*u) (S*q) := by
    constructor
    · exact mul_nonneg sp.le k0
    · norm_num [S,scale,K,kMax]; linarith only [hk]
    · exact mul_nonneg sp.le (u0.trans ut)
    · exact mul_nonneg sp.le u0
    · exact mul_le_mul_of_nonneg_left ut sp.le
    · linear_combination S*a.slice
    · exact mul_le_mul_of_nonneg_left tp sp.le
    · exact mul_le_mul_of_nonneg_left uq sp.le
    · linear_combination S*p1
    · linear_combination S*q1
    · exact mul_nonneg sp.le h0
    · linear_combination S*hp
    · linear_combination S*hq
    · linear_combination S^2*ht
    · linear_combination S^2*hu
    · linear_combination S^2*a.cutP
    · linear_combination S^2*a.cutQ
    · exact mul_nonneg sp.le ar
    · linear_combination S*a.proj.removed
    · linear_combination S^2*pr
  have pair : PairData ⟨S*t,S*p,S*r,S*h⟩ (S*k) (S*u) (S*q) (S*rd)
      (scaledSide s) (scaledSide d) :=
    ⟨big,scale_proj a.proj p1 a.slice (by linarith),
      scale_proj a.dual q1 (by linarith [a.slice]) half,
      scale_kern a.kernel g0 y0,scale_kern a.kernelD gd yd,
      mul_nonneg sp.le dr,by linear_combination S^2*qr⟩
  refine ⟨pair,?_,?_⟩
  · have col := scale_strip a.col
    have row := scale_strip a.row
    rw [mul_sub S, mul_add S p r, mul_add S x z] at col row
    have sa := (u0.trans ut).trans a.proj.dims.1
    constructor <;> dsimp only [scaledSide]
    · exact mul_nonneg sp.le sa
    · linear_combination S*af
    · linear_combination S^2*ab
    · exact mul_le_mul_of_nonneg_left xp sp.le
    · exact mul_le_mul_of_nonneg_left za sp.le
    · linear_combination S*xz
    · linear_combination S^2*rect
    · exact col
    · exact row
  · have f := scale_fresh a.fresh
    rw [mul_sub,mul_add,mul_add,mul_add,← mul_div_assoc,mul_add] at f
    exact f

end BinaryMM
