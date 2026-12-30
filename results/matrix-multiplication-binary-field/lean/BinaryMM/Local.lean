import BinaryMM.Dual
import BinaryMM.Geometry
import BinaryMM.Fresh

namespace BinaryMM.Check

structure ScalarData (v : Point) (k u q rd : ℝ) (s d : Side) (x z : ℝ) : Prop
    extends PairData v k u q rd s d where
  geom : Geometry v.t v.p v.r s.a x z
  freshProjection : FreshData v.t v.r (k+v.h-u) (k+s.y+(v.p+v.r)/2) x

variable {v : Point} {k u q rd : ℝ} {s d : Side} {x z : ℝ}

set_option maxHeartbeats 1500000 in
theorem ScalarData.localTest (a : ScalarData v k u q rd s d x z)
    (b : Box) (lo hi : ℤ) (mem : InBox v b) (hh : InHeight v lo hi) :
    reject b lo hi = false := by
  let T := b.t
  let P := b.pMax
  let lam := scale-b.p
  let U := scale-kMax-b.tMax
  let R := min b.rMax (kMax+hi-T)
  let M := kMax+hi-U
  let Md := kMax+hi-T
  let J := removedMin b.r hi
  let G := projMax T b.r lam hi M
  let L := kMax+b.tMax
  let Y := yMax G L
  let A := aMin T G L
  let B := up (P+R) 2
  let I := P+R-A
  let X := strip T R I B
  let Z := strip T I R B
  let V := aMax T R B Z.1
  let cap := volume V P B
  have eq : reject b lo hi =
      (if U ≤ 0 ∨ T ≤ 0 ∨ b.r ≤ 0 then false else
       if R < b.r ∨ P*R < T*scale ∨ kMax+hi < 2*U then true else
       if M ≤ 0 ∨ Md ≤ 0 then false else
       if J > M then true else
       if G < 0 then true else
       if I < T ∨ B*B < T*scale then true else
       if X.1 > X.2 ∨ Z.1 > Z.2 ∨ X.1+Z.1 > B then true else
       if V < A ∨ X.1 > P ∨ Z.1 > V then true else
       if V*X.2+P*Z.2 < T*scale then true else
       if max (cap X.1) (cap (B-Z.1)) < T*scale then true else
       (fresh T R M (kMax+Y+B) || dualReject U lam L lo hi M Md G V Y)) := by
    unfold reject
    change (match X, Z with
            | _, _ => _) = _
    rfl
  rw [eq]
  split
  · rfl
  rename_i pos
  push Not at pos
  obtain ⟨hu,ht,_⟩ := pos
  obtain ⟨t1,t2,p1,p2,r1,r2⟩ := mem
  obtain ⟨hl,hh⟩ := hh
  have sp := S_pos
  have k1 := a.k1
  have kp := a.k0
  have vu : (U:ℝ) ≤ u := by
    unfold U
    push_cast
    have e := a.slice
    unfold S K at *
    linarith only [e,k1,t2]
  have vR : v.r ≤ (R:ℝ) := by
    unfold R T
    push_cast
    unfold K at k1
    exact le_min r2 (by linarith only [a.short,t1,k1,hh])
  have vL : K+v.t ≤ (L:ℝ) := by
    unfold L
    rw [Int.cast_add]
    exact add_le_add le_rfl t2
  have m1 : k+v.h-u ≤ (M:ℝ) := by
    unfold M
    rw [Int.cast_sub,Int.cast_add]
    exact sub_le_sub (add_le_add k1 hh) vu
  have m2 : k+v.h-v.t ≤ (Md:ℝ) := by
    unfold Md
    rw [Int.cast_sub,Int.cast_add]
    exact sub_le_sub (add_le_add k1 hh) t1
  have vl : S-v.p ≤ (lam:ℝ) := by
    unfold lam
    rw [Int.cast_sub]
    exact sub_le_sub_left p1 _
  have half := a.toSliceData.half
  have orient := a.orient
  have t0 : 0 < v.t := (Int.cast_pos.mpr ht).trans_le t1
  have m0 : v.t ≤ k+v.h-u := by linarith only [half,orient]
  have first : ¬ (R < b.r ∨ P*R < T*scale ∨ kMax+hi < 2*U) := by
    have l1 : b.r ≤ R := Int.cast_le (R:=ℝ) |>.mp (r1.trans vR)
    have l2 : T*scale ≤ P*R := by
      have g := (mul_le_mul_of_nonneg_right t1 sp.le).trans (a.product.trans
        (mul_le_mul p2 vR a.r0 (t0.le.trans (a.tp.trans p2))))
      exact_mod_cast g
    have l3 : 2*U ≤ kMax+hi := by
      have g : 2*(U:ℝ) ≤ K+hi := by linarith only [k1,half,orient,vu,hh]
      unfold K at g
      exact_mod_cast g
    omega
  rw [ite_eq_right first]
  split
  · rfl
  obtain ⟨jr,gr⟩ := a.proj.upper k1 (t0.trans_le m0) m1 t1 r1 hh a.p1 vl
  have gn : 0 ≤ G := by exact_mod_cast a.proj.g0.trans gr
  have lk : k+v.t ≤ (L:ℝ) := by linarith only [k1,vL]
  obtain ⟨yb,ab⟩ := a.proj.supportBounds a.kernel gr lk t1 (add_nonneg kp t0.le)
  have gp : GeomPass T P B A I X.1 X.2 Z.1 Z.2 V := a.geom.pass ht t1 p2 vR ab
  rw [ite_eq_right (not_lt.mpr jr),ite_eq_right (not_lt.mpr gn),
    ite_eq_right gp.widths,ite_eq_right gp.strips,ite_eq_right gp.ranges,
    ite_eq_right gp.upper,ite_eq_right gp.cap]
  have vb : (v.p+v.r)/2 ≤ (B:ℝ) := by
    have he := ceil_ge (P+R) 2 (by decide)
    push_cast at he
    change v.p ≤ (P:ℝ) at p2
    unfold B
    linarith only [he,p2,vR]
  have vb' : k+s.y+(v.p+v.r)/2 ≤ ((kMax+Y+B:ℤ):ℝ) := by
    rw [Int.cast_add,Int.cast_add]
    exact add_le_add (add_le_add k1 yb) vb
  have ok := fresh_ok a.freshProjection ht t1 a.geom.col.pos vR
    a.geom.col.nonneg m0 m1 vb'
  have bj : v.p+v.r-s.a ≤ (I:ℝ) := by
    unfold I
    rw [Int.cast_sub,Int.cast_add]
    exact sub_le_sub (add_le_add p2 vR) ab
  have zb : (Z.1:ℝ) ≤ z :=
    (a.geom.row.rounded ht t1 bj vR (a.geom.xz.trans vb)).1
  have va : s.a ≤ (V:ℝ) := a.geom.aBound ht t1 vR vb zb
  have ok' := a.toPairData.dual_ok hu vu vl vL hl hh m1 m2 gr va yb
  rw [ok, ok']
  rfl

end BinaryMM.Check
