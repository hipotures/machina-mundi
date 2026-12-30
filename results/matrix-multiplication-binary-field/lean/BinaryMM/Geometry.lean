import BinaryMM.Strips

namespace BinaryMM.Check

def aMax (t r s Z : ℤ) :=
  let a := min scale (s+isqrt (s*s-t*scale)+1)
  if r*r < t*scale then
    let rate := max 0 ((r+t)*r-t*scale)
    min a (3*s-t*scale/r-r+up (rate*min r (s-Z)) (t*scale)) else a

def volume (a p s ξ : ℤ) := a*ξ+(p-ξ)*(s-ξ)

/-- Scaled versions of (6.2) through (6.5). -/
structure Geometry (t p r a x z : ℝ) : Prop where
  a0 : 0 ≤ a
  a1 : a ≤ S
  ab : t*S ≤ a*(p+r-a)
  xp : x ≤ p
  za : z ≤ a
  xz : x+z ≤ (p+r)/2
  rect : t*S ≤ a*x + p*z - x*z
  col : StripData t r (p+r-a) (x+z) x
  row : StripData t (p+r-a) r (x+z) z

variable {t p r a x z : ℝ} {T P R A B X Z : ℤ}

theorem Geometry.aBound (q : Geometry t p r a x z) (ht : 0 < T) (ht' : (T:ℝ) ≤ t)
    (hr : r ≤ R) (hs : (p+r)/2 ≤ (B:ℝ)) (hz : (Z:ℝ) ≤ z)
    :
    a ≤ (aMax T R B Z:ℝ) := by
  have sp := S_pos
  have hab : (T:ℝ)*S ≤ a*(2*B-a) := (mul_le_mul_of_nonneg_right ht' sp.le).trans
    (q.ab.trans (mul_le_mul_of_nonneg_left (by linarith) q.a0))
  have hs2 : (a-B)^2 ≤ (B:ℝ)*B-T*S := by linarith only [hab]
  have nn : 0 ≤ B*B-T*scale := by
    have := (sq_nonneg _).trans hs2
    unfold S at this
    exact_mod_cast this
  have base : a ≤ ((min scale (B+isqrt (B*B-T*scale)+1):ℤ):ℝ) := by
    rw [Int.cast_min,Int.cast_add,Int.cast_one,Int.cast_add]
    apply le_min q.a1
    obtain ⟨il,_,iu⟩ := sqrt_round _ nn
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul] at iu
    unfold S at hs2
    nlinarith only [il,hs2,iu]
  unfold aMax
  dsimp only
  split
  · rename_i h
    rw [Int.cast_min]
    apply le_min base
    have hR : (R:ℝ)*R < (T:ℝ)*S := by unfold S; exact_mod_cast h
    have hh := (q.col.precise ht ht' hr).resolve_left
      (not_le.mpr ((mul_le_mul_of_nonneg_left (q.col.upper.trans hr)
        (q.col.pos.trans_le hr).le).trans_lt hR))
    have hgap : (gap T R 0 0:ℝ) = ((T*scale/R:ℤ):ℝ)+R := by
      unfold gap
      rw [ite_eq_left h.le]
      simp
    rw [hgap] at hh
    let C := max 0 ((R+T)*R-T*scale)
    have rr : (rate T R:ℝ) ≤ (C:ℝ) := by
      apply Int.cast_le.mpr
      unfold rate C
      rw [mul_comm R, add_comm T R]
      exact le_max_right _ _
    have cx : x ≤ ((min R (B-Z):ℤ):ℝ) := by
      rw [Int.cast_min,Int.cast_sub]
      exact le_min (q.col.upper.trans hr) (by linarith only [hs,hz,q.xz])
    have e := mul_le_mul rr cx q.col.nonneg (Int.cast_nonneg (le_max_left _ _))
    have top := ceil_ge (C*min R (B-Z)) (T*scale) (by unfold scale; positivity)
    rw [Int.cast_mul,Int.cast_mul] at top
    have t0 := Int.cast_pos (R:=ℝ) |>.mpr ht
    apply le_of_mul_le_mul_right _ (mul_pos t0 sp)
    rw [Int.cast_add,Int.cast_sub,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    have aux := mul_le_mul_of_nonneg_right (show p+r-a+(x+z) ≤ 3*B-a by linarith [q.xz]) (mul_pos t0 sp).le
    unfold C S at *
    linarith only [hh,e,top,aux]
  · exact base

/-- Necessary tests in the same order as in reject. -/
structure GeomPass (T P B A J X Xh Z Zh V : ℤ) : Prop where
  widths : ¬ (J < T ∨ B*B < T*scale)
  strips : ¬ (X > Xh ∨ Z > Zh ∨ X+Z > B)
  ranges : ¬ (V < A ∨ X > P ∨ Z > V)
  upper : ¬ (V*Xh + P*Zh < T*scale)
  cap : ¬ (max (volume V P B X) (volume V P B (B-Z)) < T*scale)

theorem Geometry.pass (q : Geometry t p r a x z)
    (ht : 0 < T) (ht' : (T:ℝ) ≤ t) (hp : p ≤ P) (hr : r ≤ R) (ha : (A:ℝ) ≤ a) :
    let B := up (P+R) 2
    let J := P+R-A
    let X := strip T R J B
    let Z := strip T J R B
    GeomPass T P B A J X.1 X.2 Z.1 Z.2 (aMax T R B Z.1) := by
  intro B J X Z
  let V := aMax T R B Z.1
  have sp := S_pos
  have hb : (p+r)/2 ≤ (B:ℝ) := by
    have e := ceil_ge (P+R) 2 (by decide)
    push_cast at e
    unfold B
    linarith only [e,hp,hr]
  have hj : p+r-a ≤ (J:ℝ) := by
    unfold J
    push_cast
    linarith
  have hxz := q.xz.trans hb
  obtain ⟨lx,ux⟩ := q.col.rounded ht ht' hr hj hxz
  obtain ⟨lz,uz⟩ := q.row.rounded ht ht' hj hr hxz
  change (X.1:ℝ) ≤ x at lx
  change x ≤ (X.2:ℝ) at ux
  change (Z.1:ℝ) ≤ z at lz
  change z ≤ (Z.2:ℝ) at uz
  have hv : a ≤ (V:ℝ) := q.aBound ht ht' hr hb lz
  have ts := mul_le_mul_of_nonneg_right ht' sp.le
  have tj : T ≤ J := by
    have tj : (T:ℝ) ≤ (J:ℝ) := by
      apply le_of_mul_le_mul_right _ sp
      exact ts.trans (q.ab.trans ((mul_le_mul q.a1 hj q.row.pos.le sp.le).trans_eq (mul_comm _ _)))
    exact_mod_cast tj
  have tb : T*scale ≤ B*B := by
    have f : (T:ℝ)*S ≤ (B:ℝ)*B := by
      have g := mul_le_mul_of_nonneg_left (show p+r-a ≤ 2*B-a by linarith) q.a0
      linarith only [ts,q.ab,g,sq_nonneg (a-B)]
    unfold S at f
    exact_mod_cast f
  have lx' := Int.cast_le (R:=ℝ) |>.mp (lx.trans ux)
  have lz' := Int.cast_le (R:=ℝ) |>.mp (lz.trans uz)
  have sum : X.1+Z.1 ≤ B := by exact_mod_cast (add_le_add lx lz).trans hxz
  have va := Int.cast_le (R:=ℝ) |>.mp (ha.trans hv)
  have xp := Int.cast_le (R:=ℝ) |>.mp (lx.trans (q.xp.trans hp))
  have zv := Int.cast_le (R:=ℝ) |>.mp (lz.trans (q.za.trans hv))
  refine ⟨by omega,by omega,by omega,not_lt.mpr ?_,not_lt.mpr ?_⟩
  · have l1 := mul_le_mul hv ux q.col.nonneg (q.a0.trans hv)
    have l2 := mul_le_mul hp uz q.row.nonneg (q.col.nonneg.trans (q.xp.trans hp))
    have top : (T:ℝ)*S ≤ (V:ℝ)*X.2+(P:ℝ)*Z.2 := by
      linarith only [ts,q.rect,l1,l2,mul_nonneg q.col.nonneg q.row.nonneg]
    unfold S at top
    exact_mod_cast top
  · have f := ts.trans (capacity q.col.nonneg q.xp q.row.nonneg q.rect hv hp lx lz hxz)
    change T*scale ≤ max (volume V P B X.1) (volume V P B (B-Z.1))
    unfold volume
    apply Int.cast_le (R:=ℝ) |>.mp
    push_cast
    simpa only [sub_sub_cancel] using f

end BinaryMM.Check
