import BinaryMM.Coupling

/-! Section 5 with the kernel dimension after substitution eliminated.
    Use the same records for both orientations. -/
namespace BinaryMM.Check

structure Side where
  a : ℝ
  g : ℝ
  y : ℝ
  c : ℝ
  γ : ℝ

/-- Here m = k+h-u. In the opposite orientation m = k+h-t.
    The second kernel inequality follows from (5.3) on replacing
    (u-δ)₊ by its lower bound r + S - 2k - h. -/
structure Project (k h m t p r : ℝ) (s : Side) : Prop where
  support : s.a+s.g+s.y = S
  wa : t ≤ s.a
  full : s.a ≤ S
  ab : t*S ≤ s.a*(p+r-s.a)
  g0 : 0 ≤ s.g
  y0 : 0 ≤ s.y
  yi : (S+s.g+s.y)*s.y ≤ (k+t)*(s.g+s.y)
  removed : r+S-2*k-h ≤ m
  kernel : 0 ≤ S-p-(s.g+t+r-k)
  reuse : (S-p)*(r+S-2*k-h) ≤ (S-p-(s.g+t+r-k))*m

def removedMin (r H : ℤ) := max 0 (r+scale-2*kMax-H)
def projMax (t r l H M : ℤ) := kMax-t-r + up (l*(M-removedMin r H)) M
def yMax (G L : ℤ) :=
  let w := root 1 (scale-G-L) (-G*scale)
  min (up (L*w) (scale+w)) (up ((L+G)^2) (4*scale))
def aMin (t G L : ℤ) :=
  max t (max (scale-root 1 (scale-G-L) (-G*scale)) (scale-G-yMax G L))

variable {k h m t p r : ℝ} {s : Side}

theorem Project.upper (b : Project k h m t p r s)
    {T R l H M : ℤ} (hK : k ≤ K) (hm : 0 < m) (hM : m ≤ M)
    (ht : (T:ℝ) ≤ t) (hr : (R:ℝ) ≤ r) (hh : h ≤ H)
    (hp : p ≤ S) (hl : S-p ≤ l) :
    removedMin R H ≤ M ∧ s.g ≤ (projMax T R l H M : ℝ) := by
  let J := removedMin R H
  have pos : 0 < M := Int.cast_pos (R:=ℝ) |>.mp (hm.trans_le hM)
  have he : (R:ℝ)+S-2*K-H ≤ r+S-2*k-h := by linarith
  have j : (J:ℝ) ≤ m := by
    unfold J removedMin
    push_cast
    exact max_le hm.le (he.trans b.removed)
  have p0 := sub_nonneg.mpr hp
  have kn := b.kernel
  have e : (S-p)*(J:ℝ) ≤ (S-p-(s.g+t+r-k))*m := by
    unfold J removedMin
    push_cast
    rw [mul_max_of_nonneg _ _ p0]
    exact max_le (by rw [mul_zero]; exact mul_nonneg kn hm.le)
      ((mul_le_mul_of_nonneg_left he p0).trans b.reuse)
  have w := mul_le_mul_of_nonneg_left hM kn
  have jM := j.trans hM
  have cut := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr jM)
  have cev := ceil_ge (l*(M-J)) M pos
  rw [Int.cast_mul, Int.cast_sub] at cev
  have g : s.g+t+r-k ≤ (up (l*(M-J)) M : ℝ) := by
    apply le_of_mul_le_mul_right _ (hm.trans_le hM)
    linarith only [cut,w,cev,e]
  refine ⟨Int.cast_le (R:=ℝ) |>.mp jM, ?_⟩
  unfold projMax
  rw [Int.cast_add,Int.cast_sub,Int.cast_sub]
  unfold J at g
  unfold K at hK
  linarith only [g,ht,hr,hK]

theorem Project.supportBounds (b : Project k h m t p r s)
    {G L T : ℤ} {γd : ℝ}
    (a : KernelData (k+t) s.g s.y s.c s.γ γd) (hG : s.g ≤ G) (hL : k+t ≤ L)
    (ht : (T:ℝ) ≤ t) (h0 : 0 ≤ k+t) :
    s.y ≤ (yMax G L : ℝ) ∧ (aMin T G L : ℝ) ≤ s.a := by
  let W := root 1 (scale-G-L) (-G*scale)
  have sp := S_pos
  have w0 : 0 ≤ s.g+s.y := add_nonneg b.g0 b.y0
  have w : s.g+s.y ≤ (W:ℝ) := by
    apply le_of_lt
    apply root_upper _ _ _ (by decide)
    push_cast
    have hg := mul_le_mul_of_nonneg_right hG (add_nonneg sp.le w0)
    have hl := mul_le_mul_of_nonneg_right hL w0
    have e := b.yi
    unfold S at *
    linarith only [hg,hl,e]
  have hw : 0 < scale+W := by
    have hh : 0 < (scale:ℝ)+W := by unfold S at sp; linarith only [sp,w0,w]
    exact_mod_cast hh
  have yb : s.y ≤ (yMax G L : ℝ) := by
    unfold yMax
    dsimp only
    rw [Int.cast_min]
    apply le_min _ (a.cap hL hG)
    apply le_of_mul_le_mul_right _ (Int.cast_pos (R:=ℝ) |>.mpr hw)
    change s.y * ((scale+W:ℤ):ℝ) ≤ (up (L*W) (scale+W):ℝ) * ((scale+W:ℤ):ℝ)
    apply le_trans _ (ceil_ge _ _ hw)
    rw [Int.cast_mul,Int.cast_add]
    have wP := mul_le_mul_of_nonneg_right w (show 0 ≤ k+t-s.y by
      by_cases h : s.g+s.y = 0
      · linarith [b.g0]
      · apply nonneg_of_mul_nonneg_left _ (lt_of_le_of_ne w0 (Ne.symm h))
        linarith only [b.yi, mul_nonneg sp.le b.y0])
    linarith only [b.yi,wP,mul_le_mul_of_nonneg_right hL (w0.trans w)]
  refine ⟨yb,?_⟩
  unfold aMin
  rw [Int.cast_max,Int.cast_max,Int.cast_sub,Int.cast_sub,Int.cast_sub]
  have e := b.support
  unfold S at e
  unfold W at w
  exact max_le (ht.trans b.wa) (max_le (by linarith only [e,w]) (by linarith only [e,hG,yb]))

def dualMin (u ν H M : ℤ) :=
  let c := ν*scale/M
  max 0 (u-kMax+c*(ν-2*kMax-H)/scale+isqrt (4*c*(scale+c)*u/scale))

private theorem amgmRound {C U : ℤ} {s b : ℝ} (hc : 0 ≤ C) (hu : 0 ≤ U)
    (hs : 0 ≤ s) (hb : 0 ≤ b) (prod : (U:ℝ)*S ≤ s*b) :
    (isqrt (4*C*(scale+C)*U/scale):ℝ)*S ≤ (S+C)*b+C*s := by
  have sp := S_pos
  have c0 : 0 ≤ (C:ℝ) := Int.cast_nonneg hc
  have h0 : 0 < scale := by decide
  have e := floor_le (4*C*(scale+C)*U) scale h0
  have nn : 0 ≤ 4*C*(scale+C)*U/scale := Int.ediv_nonneg (by positivity) h0.le
  have sq := (sqrt_round _ nn).2.1
  push_cast at e
  have he : (isqrt (4*C*(scale+C)*U/scale):ℝ)^2*S ≤ 4*C*(S+C)*U :=
    (mul_le_mul_of_nonneg_right sq sp.le).trans e
  have up : ((isqrt (4*C*(scale+C)*U/scale):ℝ)*S)^2 ≤ ((S+C)*b+C*s)^2 := by
    linear_combination S*he + (4*(C:ℝ)*(S+C))*prod + sq_nonneg ((S+C)*b-C*s)
  exact le_of_sq_le_sq up (by positivity)

theorem Project.dualLower (a : Project k h m t p r s)
    {U ν H M : ℤ} (hK : k ≤ K) (hm : 0 < m) (hM : m ≤ M)
    (hu : 0 < U) (ht : (U:ℝ) ≤ t) (hh : h ≤ H)
    (hp : (ν:ℝ) ≤ S-p) (hn : 0 ≤ ν) :
    (dualMin U ν H M : ℝ) ≤ s.y := by
  let c := ν*scale/M
  have sp := S_pos
  have si : 0 < scale := by decide
  have mp : 0 < M := Int.cast_pos (R:=ℝ) |>.mp (hm.trans_le hM)
  have c0 : 0 ≤ c := Int.ediv_nonneg (by positivity) mp.le
  have cr : 0 ≤ (c:ℝ) := Int.cast_nonneg c0
  have u0 : 0 < (U:ℝ) := Int.cast_pos.mpr hu
  have sa := (u0.trans_le ht).trans_le a.wa
  have sb : 0 ≤ p+r-s.a :=
    nonneg_of_mul_nonneg_right ((mul_pos (u0.trans_le ht) sp).le.trans a.ab) sa
  have am := amgmRound c0 hu.le sa.le sb
    ((mul_le_mul_of_nonneg_right ht sp.le).trans a.ab)
  have bound : (c:ℝ)*m ≤ (S-p)*S := by
    have e := floor_le (ν*scale) M mp
    rw [Int.cast_mul] at e
    exact (mul_le_mul_of_nonneg_left hM cr).trans (e.trans
      (mul_le_mul_of_nonneg_right hp sp.le))
  have use : (c:ℝ)*(r+S-2*k-h) ≤ (S-p-(s.g+t+r-k))*S := by
    rcases le_total (r+S-2*k-h) 0 with l|l
    · exact (mul_nonpos_of_nonneg_of_nonpos cr l).trans (mul_nonneg a.kernel sp.le)
    apply le_of_mul_le_mul_right _ hm
    linear_combination (r+S-2*k-h)*bound + S*a.reuse
  have fl := floor_le (c*(ν-2*kMax-H)) scale si
  rw [Int.cast_mul,Int.cast_sub,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at fl
  change ((max 0 (U-kMax+c*(ν-2*kMax-H)/scale+isqrt (4*c*(scale+c)*U/scale)) : ℤ):ℝ) ≤ s.y
  rw [Int.cast_max,Int.cast_zero,Int.cast_add,Int.cast_add,Int.cast_sub]
  apply max_le a.y0
  apply le_of_mul_le_mul_right _ sp
  have shift : (ν:ℝ)-2*K-H ≤ S-p-2*k-h := by linarith
  have tK := mul_le_mul_of_nonneg_right (sub_le_sub ht hK) sp.le
  have sh := mul_le_mul_of_nonneg_left shift cr
  have sa' := a.support
  unfold K S at *
  linear_combination fl + am + use + sh + tK - (scale:ℝ)*sa'

end BinaryMM.Check
