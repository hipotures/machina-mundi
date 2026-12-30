import BinaryMM.Projection

namespace BinaryMM.Check

/-- All variables in one orientation, and the subset of constraints
    required in the dual orientation. -/
structure PairData (v : Point) (k u q rd : ℝ) (s d : Side) : Prop extends SliceData v k u q where
  proj : Project k v.h (k+v.h-u) v.t v.p v.r s
  dual : Project k v.h (k+v.h-v.t) u q rd d
  kernel : KernelData (k+v.t) s.g s.y s.c s.γ d.γ
  kernelD : KernelData (k+u) d.g d.y d.c d.γ s.γ
  rd0 : 0 ≤ rd
  qr : u*S ≤ q*rd

variable {v : Point} {k u q rd : ℝ} {s d : Side}

theorem SliceData.half (a : SliceData v k u q) : 2*v.t ≤ k+v.h := by
  have hh : 0 ≤ k+v.h-v.t := by linarith [a.short, a.r0]
  have h := a.first.trans (mul_le_mul_of_nonneg_right a.p1 hh)
  have := le_of_mul_le_mul_left (show S*v.t ≤ S*(k+v.h-v.t) by linarith) S_pos
  linarith

def nuDen (lam L low : ℤ) := lam+2*(L-kMax)+kMax-scale-low
def nuMin (lam L low : ℤ) := if low > 0 then low*scale/nuDen lam L low else 0

theorem SliceData.nuBounds (a : SliceData v k u q) {U lam L low M : ℤ}
    (hu : 0 < U) (hu' : (U:ℝ) ≤ u)
    (hl : S-v.p ≤ lam) (hL : K+v.t ≤ L)
    (hh : (low:ℝ) ≤ v.h) (hm : k+v.h-u ≤ M) :
    ¬ (low > 0 ∧ nuDen lam L low ≤ 0) ∧
    0 ≤ nuMin lam L low ∧ (nuMin lam L low:ℝ) ≤ S-q ∧
    S-q ≤ ((scale-U*scale/M:ℤ):ℝ) ∧ S-q < S := by
  let den := nuDen lam L low
  have sp := S_pos
  have uq := a.uq
  have up : 0 < u := (Int.cast_pos.mpr hu).trans_le hu'
  have qp := up.trans_le uq
  have q1 := a.q1
  have m0 : 0 < (M:ℝ) := by linarith [a.half,a.orient]
  have ub : S-q ≤ ((scale-U*scale/M:ℤ):ℝ) := by
    rw [Int.cast_sub]
    apply sub_le_sub_left
    apply le_of_mul_le_mul_right _ m0
    have e := floor_le (U*scale) M (Int.cast_pos (R:=ℝ) |>.mp m0)
    rw [Int.cast_mul] at e
    exact e.trans ((mul_le_mul_of_nonneg_right hu' sp.le).trans
      (a.second.trans (mul_le_mul_of_nonneg_left hm qp.le)))
  have kn : k+v.t+u-v.p-v.h ≤ (den:ℝ) := by
    unfold den nuDen
    push_cast
    have e := a.k1
    unfold K S at *
    linarith only [e,hl,hL,hh,a.orient]
  have est : (low:ℝ)*S ≤ (S-q)*den := by
    linarith only [a.cutQ,mul_le_mul_of_nonneg_left kn (sub_nonneg.mpr q1),
      mul_le_mul_of_nonneg_left hh sp.le]
  have easy (h : low > 0) : 0 < den := by
    have h' := (mul_pos (Int.cast_pos.mpr h) sp).trans_le est
    exact Int.cast_pos (R:=ℝ) |>.mp (pos_of_mul_pos_right h' (sub_nonneg.mpr q1))
  refine ⟨fun h => (easy h.1).not_ge h.2, ?_, ?_, ub, by linarith⟩
  · unfold nuMin
    split
    · rename_i h
      exact Int.ediv_nonneg (mul_nonneg h.le (by decide)) (easy h).le
    · exact le_rfl
  · unfold nuMin
    split
    · rename_i h
      apply le_of_mul_le_mul_right _ (Int.cast_pos (R:=ℝ) |>.mpr (easy h))
      have fr := floor_le (low*scale) den (easy h)
      rw [Int.cast_mul] at fr
      exact fr.trans est
    · simpa using sub_nonneg.mpr q1

theorem PairData.dual_ok (a : PairData v k u q rd s d)
    {U lam L low H M Md G A Y : ℤ}
    (hu : 0 < U) (hu' : (U:ℝ) ≤ u)
    (hl : S-v.p ≤ lam) (hL : K+v.t ≤ L)
    (hh : (low:ℝ) ≤ v.h) (hh' : v.h ≤ H) (hm : k+v.h-u ≤ M)
    (hd : k+v.h-v.t ≤ Md)
    (hg : s.g ≤ G) (ha : s.a ≤ A) (hy : s.y ≤ Y) :
    dualReject U lam L low H M Md G A Y = false := by
  let ν := nuMin lam L low
  let νhi := scale-U*scale/M
  let R := U*scale/(scale-ν)
  let Gd := projMax U R νhi H Md
  let yd := dualMin U ν H Md
  let y := max 0 (scale-A-G)
  obtain ⟨nd,nn,nl,nh,ns⟩ := a.nuBounds hu hu' hl hL hh hm
  have hn : ¬ (ν > νhi ∨ ν ≥ scale) := by
    have le : ν ≤ νhi := Int.cast_le (R:=ℝ) |>.mp (nl.trans nh)
    have lt : ν < scale := Int.cast_lt (R:=ℝ) |>.mp (nl.trans_lt ns)
    omega
  have rdBound : (R:ℝ) ≤ rd := by
    have pos : 0 < scale-ν := by omega
    apply le_of_mul_le_mul_right _ (Int.cast_pos (R:=ℝ) |>.mpr pos)
    have le := floor_le (U*scale) (scale-ν) pos
    rw [Int.cast_mul] at le
    refine le.trans ((mul_le_mul_of_nonneg_right hu' S_pos.le).trans (a.qr.trans ?_))
    rw [mul_comm rd, Int.cast_sub]
    apply mul_le_mul_of_nonneg_right _ a.rd0
    change (ν:ℝ) ≤ (scale:ℝ)-q at nl
    linarith only [nl]
  have mu : 0 < k+v.h-v.t := by
    have up := Int.cast_pos (R:=ℝ) |>.mpr hu
    linarith only [up,hu',a.orient,a.toSliceData.half]
  obtain ⟨hj,gg⟩ := a.dual.upper a.k1 mu hd hu' rdBound hh' a.q1 nh
  have lower := a.dual.dualLower a.k1 mu hd hu hu' hh' nl nn
  have yg : 0 ≤ Gd := by exact_mod_cast a.dual.g0.trans gg
  have yb : (y:ℝ) ≤ s.y := by
    unfold y
    push_cast
    apply max_le a.proj.y0
    have se := a.proj.support
    unfold S at se
    linarith only [hg,ha,se]
  have yY : y ≤ Y := Int.cast_le (R:=ℝ) |>.mp (yb.trans hy)
  have lh : k+v.t ≤ (L:ℝ) := by linarith [a.k1]
  have ld : k+u ≤ (L:ℝ) := by linarith [a.orient]
  have sq : 4*scale*yd ≤ (L+Gd)^2 := by
    have le := a.kernelD.amgm ld gg
    have lo := mul_le_mul_of_nonneg_right lower S_pos.le
    have e : 4*S*(yd:ℝ) ≤ ((L:ℝ)+Gd)^2 := by
      change 4*d.y*S ≤ ((L:ℝ)+Gd)^2 at le
      change (yd:ℝ)*S ≤ d.y*S at lo
      linarith only [le,lo]
    unfold S at e
    exact_mod_cast e
  have a1 : d.g+d.y ≤ S-U := by linarith only [a.dual.support,a.dual.wa,hu']
  have a2 : s.g+s.y ≤ S-U := by linarith only [a.proj.support,a.proj.wa,a.orient,hu']
  have y0 : 0 ≤ y := le_max_left _ _
  have yd0 : 0 ≤ yd := le_max_left _ _
  have ok1 := a.kernel.coupled_ok a.kernelD yb lower y0 hg gg lh ld a1
  have ok2 := a.kernelD.coupled_ok a.kernel lower yb yd0 gg hg ld lh a2
  have good : ¬ (Gd < 0 ∨ y > Y ∨ 4*scale*yd > (L+Gd)^2) := by omega
  change (if low > 0 ∧ nuDen lam L low ≤ 0 then true else
    if ν > νhi ∨ ν ≥ scale then true else
    if removedMin R H > Md then true else
    if Gd < 0 ∨ y > Y ∨ 4*scale*yd > (L+Gd)^2 then true else
    !(coupled y yd G Gd L U && coupled yd y Gd G L U)) = false
  rw [ite_eq_right nd, ite_eq_right hn, ite_eq_right (not_lt.mpr hj),
    ite_eq_right good,ok1,ok2]
  rfl

end BinaryMM.Check
