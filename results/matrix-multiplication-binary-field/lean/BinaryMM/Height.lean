import BinaryMM.Rounding

/-! Section 8, initial box and the two quadratic upper bounds on h.
All dimensions are measured in units of 10⁻⁹. In particular S represents 1. -/
namespace BinaryMM.Check

noncomputable abbrev S : ℝ := scale
noncomputable abbrev K : ℝ := kMax

theorem S_pos : 0 < S := by norm_num [S, scale]

/-- Equations (4.1) through (4.3), the elementary dimension bounds,
    and the first orientation of (5.2) and (6.2), with factors of S
    inserted to make the quadratic inequalities homogeneous. -/
structure SliceData (v : Point) (k u q : ℝ) : Prop where
  k0 : 0 ≤ k
  k1 : k ≤ K
  t0 : 0 ≤ v.t
  u0 : 0 ≤ u
  orient : u ≤ v.t
  slice : S ≤ k + v.t + u
  tp : v.t ≤ v.p
  uq : u ≤ q
  p1 : v.p ≤ S
  q1 : q ≤ S
  h0 : 0 ≤ v.h
  hp : v.h ≤ S-v.p
  hq : v.h ≤ S-q
  first : v.t * S ≤ v.p * (k+v.h-v.t)
  second : u * S ≤ q * (k+v.h-u)
  cutP : S*v.h ≤ (S-v.p)*(k+v.t+u-q-v.h)
  cutQ : S*v.h ≤ (S-q)*(k+v.t+u-v.p-v.h)
  r0 : 0 ≤ v.r
  short : v.t+v.r ≤ k+v.h
  product : v.t*S ≤ v.p*v.r

variable {v : Point} {k u q : ℝ}

theorem SliceData.hsmall (a : SliceData v k u q) : v.h < 400000000 := by
  have hp := a.p1
  have hm := mul_le_mul_of_nonneg_left
    (show k+v.t+u-q-v.h ≤ K+v.p-v.h by linarith [a.tp, a.uq, a.k1])
    (sub_nonneg.mpr hp)
  have cut := a.cutP.trans hm
  by_contra! h
  have e := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*S-v.p by linarith [S_pos])
  norm_num [S, scale, K, kMax] at cut e
  nlinarith only [cut, e, sq_nonneg (v.p - 422000000)]

theorem SliceData.initial (a : SliceData v k u q) : InBox v start := by
  have vt : 222000000 ≤ v.t := by
    have := a.slice
    have := a.k1
    norm_num [S, scale, K, kMax] at *
    linarith [a.orient]
  have hr : v.t ≤ v.r := by
    apply le_of_mul_le_mul_right _ S_pos
    exact a.product.trans (mul_le_mul_of_nonneg_right a.p1 a.r0 |>.trans_eq (mul_comm _ _))
  have small := a.hsmall
  have sp := S_pos
  have km := a.k1
  have tt : v.t < 440000000 := by
    by_contra! big
    have h := a.first
    have tp := a.tp
    have p1 := a.p1
    have hp := a.hp
    norm_num [K,kMax,S,scale] at h km p1 hp
    have p0 : 0 ≤ v.p := by linarith
    have m : k+v.h-v.t ≤ 516000000 := by linarith
    have pg : 850000000 < v.p := by
      linarith only [h, big, mul_le_mul_of_nonneg_left m p0]
    have m' : k+v.h-v.t ≤ 266000000 := by linarith
    linarith only [h,big,p1,mul_le_mul_of_nonneg_left m' p0]
  have p := a.p1
  have le := a.tp
  have sh := a.short
  norm_num [InBox,start,S,scale,K,kMax] at p km ⊢
  exact ⟨vt,tt.le,vt.trans le,p,vt.trans hr,by linarith⟩

theorem SliceData.twice (a : SliceData v k u q) : 2*u ≤ K+v.h := by
  have hh : 0 ≤ k+v.h-u := by linarith [a.short, a.r0, a.orient]
  have h := a.second.trans (mul_le_mul_of_nonneg_right a.q1 hh)
  have := le_of_mul_le_mul_left (show S*u ≤ S*(k+v.h-u) by linarith) S_pos
  linarith [a.k1]

theorem SliceData.firstQuad (a : SliceData v k u q)
    {d l : ℝ} (hd : 0 < d) (hu : d ≤ u) (ht : d+v.t+k ≤ S)
    (hl : S-v.p ≤ l) :
    (S+l)*v.h^2 + ((S+l)*(K-d)-l*S)*v.h + l*S*(2*d-K) ≤ 0 := by
  have small := a.hsmall
  have M1 : K+v.h ≤ S := by norm_num [S,scale,K,kMax]; linarith
  have M2 := a.twice
  have hM : 0 ≤ K+v.h-d := by linarith
  have l0 : 0 ≤ l := by linarith [a.p1]
  have q0 : 0 ≤ q := a.u0.trans a.uq
  have p := mul_le_mul_of_nonneg_left (show k+v.h-u ≤ K+v.h-d by linarith [a.k1]) q0
  have hq : d*S ≤ (q-u+d)*(K+v.h-d) := by
    have e := mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ S-(K+v.h-d) by linarith)
    linarith only [e,p,a.second]
  have hs : S*v.h ≤ l*(S-q+u-d-v.h) := by
    refine a.cutP.trans (mul_le_mul ?_ ?_ ?_ l0)
    · exact hl
    · linarith
    · linarith [a.slice, a.hq]
  have hq' := mul_le_mul_of_nonneg_left hq l0
  linear_combination (K+v.h-d)*hs + hq'

/-- The extra guard is checked using an upper bound m₁ on m.
    Transport it back to m by cross multiplication. -/
private theorem guard_down {d m m₁ l : ℝ}
    (hd : 0 < d) (hm : 2*d ≤ m) (hm₁ : m ≤ m₁)
    (test : (m₁-2*d)*(2*m₁-3*d) ≤ l*m₁) :
    (m-2*d)*(2*m-3*d) ≤ l*m := by
  have pos : 0 < m₁ := by linarith
  have prod : 0 ≤ 2*m*m₁-6*d^2 := by
    nlinarith [mul_le_mul hm (hm.trans hm₁) (by linarith) (by linarith)]
  have adj := mul_nonneg (sub_nonneg.mpr hm₁) prod
  have m0 : 0 ≤ m := by linarith
  apply le_of_mul_le_mul_left _ pos
  linear_combination m*test + adj

theorem SliceData.secondQuad (a : SliceData v k u q)
    {d l m₁ : ℝ} (hd : 0 < d) (hu : d ≤ u) (ht : d+v.t+k ≤ S)
    (hl : S-v.p ≤ l) (hm₁ : K+v.h ≤ m₁)
    (guard : (m₁-2*d)*(2*m₁-3*d) ≤ (S-v.p)*m₁) :
    2*v.h^2 + (2*K-3*d-l)*v.h + l*(2*d-K) ≤ 0 := by
  let m := K+v.h
  have hm : 2*u ≤ m := a.twice
  have md : 2*d ≤ m := by linarith
  have aux := guard_down hd md hm₁ guard
  have m0 : 0 < m := by linarith
  have sh : (S-q)*(m-u) ≤ S*(m-2*u) := by
    have e := mul_le_mul_of_nonneg_left (a.k1) (show 0 ≤ q by linarith [a.uq])
    unfold m
    linarith only [a.second, e]
  have ht' : S*v.h ≤ (S-q)*(l+u-d-v.h) :=
    a.cutQ.trans (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr a.q1))
  have pos : 0 ≤ l+u-d-v.h := by linarith [a.hp]
  have msub : 0 ≤ m-u := by linarith
  have step : (2*m-3*u)*v.h ≤ (m-2*u)*(l+u-d) := by
    apply le_of_mul_le_mul_left _ S_pos
    linear_combination (m-u)*ht' + (l+u-d-v.h)*sh
  have step' : (m-2*u)*(2*m-3*d) ≤ l*m := by
    have : 0 ≤ 2*m-3*d := by linarith
    exact (mul_le_mul_of_nonneg_right (by linarith : m-2*u ≤ m-2*d) this).trans
      (aux.trans (mul_le_mul_of_nonneg_right hl m0.le))
  have f : (2*m-3*d)*v.h ≤ l*(m-2*d) := by
    have nn : 0 ≤ 2*m-3*d := by linarith
    have nn' : 0 ≤ u-d := by linarith
    apply le_of_mul_le_mul_left _ (show 0 < 2*m-3*u by linarith)
    linear_combination (2*m-3*d)*step + (u-d)*step'
  unfold m at f
  linarith only [f]

theorem SliceData.height (a : SliceData v k u q)
    (b : Box) (validB : valid b = true) (mem : InBox v b) :
    InHeight v (bounds b).1 (bounds b).2 := by
  let lam := scale-b.p
  let d := scale-kMax-b.tMax
  let low := max 0 (max (b.t+b.r-kMax) (b.t+b.t*scale/b.pMax-kMax))
  let H := root (scale+lam) ((scale+lam)*(kMax-d)-lam*scale) (lam*scale*(2*d-kMax))
  let m := kMax+H
  let H' := root 2 (2*kMax-3*d-lam) (lam*(2*d-kMax))
  obtain ⟨ta,tb,pa,pb,ra,_⟩ := mem
  simp only [valid,start] at validB
  replace validB := of_decide_eq_true validB
  have pos : 0 < b.pMax := by
    have := a.initial
    norm_num [InBox,start] at this
    exact Int.cast_pos (R:=ℝ) |>.mp (by linarith)
  have pl : 0 ≤ lam := by
    have : (b.p : ℝ) ≤ S := pa.trans a.p1
    exact sub_nonneg.mpr (Int.cast_le (R:=ℝ) |>.mp this)
  have hd : 0 < (d : ℝ) := by
    have ti := validB.2.1
    norm_num [d,scale,kMax]
    exact_mod_cast (show b.tMax < 444000000 by omega)
  have hd' : (d : ℝ) + v.t + k ≤ S := by
    simp only [d, Int.cast_sub]
    change S-K-_+_+_ ≤ S
    linarith [a.k1]
  have hu : (d : ℝ) ≤ u := by linarith [a.slice]
  have hl : S-v.p ≤ (lam : ℝ) := by
    rw [show (lam : ℝ) = S - b.p from Int.cast_sub _ _]
    linarith
  have lo : (low : ℝ) ≤ v.h := by
    have fr := floor_le (b.t*scale) b.pMax pos
    rw [Int.cast_mul] at fr
    have f : ((b.t*scale/b.pMax : ℤ) : ℝ) ≤ v.r := by
      apply le_of_mul_le_mul_right _ (Int.cast_pos (R:=ℝ) |>.mpr pos)
      exact fr.trans ((mul_le_mul_of_nonneg_right ta S_pos.le).trans
        (a.product.trans ((mul_le_mul_of_nonneg_right pb a.r0).trans_eq (mul_comm _ _))))
    simp only [low, Int.cast_max,Int.cast_zero,Int.cast_sub,Int.cast_add]
    refine max_le a.h0 (max_le ?_ ?_) <;> linarith [a.k1,a.short]
  have hh : v.h < (H : ℝ) := by
    have hpos : 0 < scale+lam := by unfold scale; omega
    apply root_upper _ _ _ hpos
    push_cast
    exact a.firstQuad hd hu hd' hl
  have hlh : low ≤ H := Int.cast_le (R:=ℝ) |>.mp (lo.trans hh.le)
  have hM : K+v.h ≤ (m : ℝ) := by
    simp only [m,Int.cast_add,K]
    linarith
  have hm : 2*d ≤ m := by
    have := a.twice
    have : 2*(d:ℝ) ≤ m := by linarith
    exact_mod_cast this
  have neq : ¬ (H < low ∨ m < 2*d) :=
    not_or.mpr ⟨not_lt.mpr hlh, not_lt.mpr hm⟩
  have hs : (m-2*d)*(2*m-3*d) ≤ (scale-b.pMax)*m → v.h ≤ (H' : ℝ) := by
    intro he
    have hR : ((m : ℝ)-2*d)*(2*m-3*d) ≤ ((scale : ℝ)-b.pMax)*m := by exact_mod_cast he
    have posM : 0 ≤ (m : ℝ) := by linarith [a.twice]
    have hg := hR.trans (mul_le_mul_of_nonneg_right
      (show (scale : ℝ)-b.pMax ≤ S-v.p by unfold S; linarith) posM)
    apply le_of_lt
    apply root_upper _ _ _ (by decide)
    push_cast
    exact a.secondQuad hd hu hd' hl hM hg
  change InHeight v (if H < low ∨ m < 2*d then (low,low-1)
    else if (scale-b.pMax)*m ≥ (m-2*d)*(2*m-3*d) then (low,min H H') else (low,H)).1
    (bounds b).2
  unfold bounds
  dsimp only
  rw [ite_eq_right neq]
  split
  · rename_i h
    exact ⟨lo, by dsimp only; rw [Int.cast_min]; exact le_min hh.le (hs h)⟩
  · exact ⟨lo,hh.le⟩

end BinaryMM.Check
