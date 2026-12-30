import BinaryMM.Height

/-! Section 6, the two strip alternatives and their interval tests.
The witness d avoids a square root in the statement of the second branch. -/
namespace BinaryMM.Check

/-- t, i, j, s and ξ have all been multiplied by S. For the second
    alternative take d to minimize d + t S / d subject to d i ≥ t S. -/
structure StripData (t i j s ξ : ℝ) : Prop where
  pos : 0 < i
  nonneg : 0 ≤ ξ
  upper : ξ ≤ i
  either : t*S ≤ i*ξ ∨ ∃ d : ℝ, 0 < d ∧ t*S ≤ i*d ∧
    (d+t*S/d-j-s)*t*S ≤ (i*(t+i)-t*S)*ξ

def gap (t i j s : ℤ) := (if i*i ≤ t*scale then t*scale/i + i else isqrt (4*t*scale)) - j - s
def rate (t i : ℤ) := i*(t+i)-t*scale

private theorem floorGap {t i j s : ℤ} {T I J A d : ℝ}
    (ht : 0 < t) (ht' : (t:ℝ) ≤ T) (hi : 0 < I) (hi' : I ≤ i)
    (hj : J ≤ j) (hs : A ≤ s)
    (hd : 0 < d) (hid : T*S ≤ I*d) :
    (gap t i j s : ℝ) ≤ d+T*S/d-J-A := by
  have t0 : 0 < (t:ℝ) := Int.cast_pos.mpr ht
  have i0 : 0 < (i:ℝ) := hi.trans_le hi'
  have i0' : 0 < i := Int.cast_pos (R:=ℝ) |>.mp i0
  have part := mul_le_mul_of_nonneg_right ht' S_pos.le
  have div : T*S = T*S/d*d := (div_mul_cancel₀ _ hd.ne').symm
  have aux : T*S/d ≤ (i:ℝ) := (div_le_iff₀ hd).mpr
    (hid.trans (mul_le_mul_of_nonneg_right hi' hd.le))
  unfold gap
  rw [Int.cast_sub,Int.cast_sub]
  split
  · rename_i h
    have low : (i:ℝ)*i ≤ (t:ℝ)*S := by unfold S; exact_mod_cast h
    have id' : (i:ℝ) ≤ d := by
      apply le_of_mul_le_mul_left _ i0
      linarith only [low,part,hid,mul_le_mul_of_nonneg_right hi' hd.le]
    have fr := floor_le (t*scale) i i0'
    rw [Int.cast_mul] at fr
    rw [Int.cast_add]
    apply le_of_mul_le_mul_left _ i0
    have prod := mul_nonneg (sub_nonneg.mpr id') (sub_nonneg.mpr aux)
    unfold S at *
    linarith only [div,fr,part,prod,mul_le_mul_of_nonneg_left hj i0.le,
      mul_le_mul_of_nonneg_left hs i0.le]
  · have sq := sqrt_round (4*t*scale) (by unfold scale; positivity)
    have sq' := sq.2.1
    push_cast at sq'
    have h0 : 0 < T*S/d := div_pos (mul_pos (t0.trans_le ht') S_pos) hd
    have : (isqrt (4*t*scale) : ℝ) ≤ d+T*S/d := by
      have hh := sq_nonneg (d-T*S/d)
      change _ ≤ 4*(t:ℝ)*S at sq'
      nlinarith only [sq',hh,div,part,hd,h0,sq.1]
    linarith only [this,hj,hs]

theorem StripData.precise {t i : ℤ} {T I J A ξ : ℝ} (a : StripData T I J A ξ)
    (ht : 0 < t) (ht' : (t:ℝ) ≤ T) (hi' : I ≤ i) :
    (t:ℝ)*S ≤ i*ξ ∨ ((gap t i 0 0 : ℝ)-J-A)*t*S ≤ (rate t i : ℝ)*ξ := by
  have t0 : 0 < (t:ℝ) := Int.cast_pos.mpr ht
  have i0 := a.pos.trans_le hi'
  have htS := mul_le_mul_of_nonneg_right ht' S_pos.le
  rcases a.either with h|⟨d,hd,hid,hx⟩
  · exact Or.inl (htS.trans (h.trans (mul_le_mul_of_nonneg_right hi' a.nonneg)))
  right
  have h : (gap t i 0 0:ℝ)-J-A ≤ d+T*S/d-J-A := by
    have e := floorGap (J:=0) (A:=0) (j:=0) (s:=0) ht ht' a.pos hi' (by simp) (by simp) hd hid
    linarith only [e]
  have hr : (I*(T+I)-T*S)*(t:ℝ) ≤ (rate t i : ℝ)*T := by
    unfold rate
    push_cast
    have sq := mul_self_le_mul_self a.pos.le hi'
    have hT := t0.trans_le ht'
    unfold S
    linear_combination ((t:ℝ)*T)*hi' + (t:ℝ)*sq + (i:ℝ)^2*ht'
  apply le_of_mul_le_mul_right _ (t0.trans_le ht')
  have qq := mul_le_mul_of_nonneg_right hr a.nonneg
  have hT := t0.trans_le ht'
  have sp := S_pos
  linear_combination (T*(t:ℝ)*S)*h + (t:ℝ)*hx + qq

theorem StripData.box {t i j s : ℤ} {T I J A ξ : ℝ} (a : StripData T I J A ξ)
    (ht : 0 < t) (ht' : (t:ℝ) ≤ T) (hi' : I ≤ i) (hj : J ≤ j) (hs : A ≤ s) :
    (t:ℝ)*S ≤ i*ξ ∨ (gap t i j s : ℝ)*t*S ≤ (rate t i : ℝ)*ξ := by
  apply (a.precise ht ht' hi').imp_right
  intro h
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Int.cast_nonneg ht.le)) S_pos.le) h
  have eq : gap t i j s = gap t i 0 0 - j - s := by simp [gap]
  rw [eq,Int.cast_sub,Int.cast_sub]
  linarith

theorem StripData.linear {t i j s : ℤ} {T I J A ξ : ℝ} (a : StripData T I J A ξ)
    (ht : 0 < t) (ht' : (t:ℝ) ≤ T) (hi' : I ≤ i) (hj : J ≤ j) (hs : A ≤ s)
    (small : i*i < t*scale) :
    (gap t i j s : ℝ)*t*S ≤ (rate t i : ℝ)*ξ := by
  refine (a.box ht ht' hi' hj hs).resolve_left ?_
  have h : (i:ℝ)*i < (t:ℝ)*S := by unfold S; exact_mod_cast small
  exact not_le.mpr ((mul_le_mul_of_nonneg_left (a.upper.trans hi') (a.pos.trans_le hi').le).trans_lt h)

theorem StripData.rounded {t i j s : ℤ} {T I J A ξ : ℝ} (a : StripData T I J A ξ)
    (ht : 0 < t) (ht' : (t:ℝ) ≤ T) (hi' : I ≤ i) (hj : J ≤ j) (hs : A ≤ s) :
    ((strip t i j s).1 : ℝ) ≤ ξ ∧ ξ ≤ ((strip t i j s).2 : ℝ) := by
  have t0 : 0 < (t:ℝ) := Int.cast_pos.mpr ht
  have i0 := a.pos.trans_le hi'
  have i0' : 0 < i := Int.cast_pos (R:=ℝ) |>.mp i0
  have sp := S_pos
  let G := gap t i j s
  let R := rate t i
  have lower (h : (t:ℝ)*S ≤ i*ξ) : ((t*scale/i : ℤ) : ℝ) ≤ ξ := by
    have e := floor_le (t*scale) i i0'
    rw [Int.cast_mul] at e
    apply le_of_mul_le_mul_right _ i0
    exact e.trans (h.trans_eq (mul_comm _ _))
  change ((if G > 0 then if R > 0 then min (t*scale/i) (G*t*scale/R) else t*scale/i
      else 0 : ℤ) : ℝ) ≤ ξ ∧
    ξ ≤ ((if R < 0 then min i (up (-G*t*scale) (-R)) else i : ℤ) : ℝ)
  constructor
  · split
    · rename_i hG
      rcases a.box ht ht' hi' hj hs with h|h
      · split
        · rw [Int.cast_min]; exact min_le_of_left_le (lower h)
        · exact lower h
      · have gpos : 0 < (G:ℝ) := Int.cast_pos.mpr hG
        have rpos : 0 < R := by
          by_contra! hR
          have neg : (R:ℝ) ≤ 0 := Int.cast_nonpos.mpr hR
          exact (not_le.mpr (mul_pos (mul_pos gpos t0) sp))
            (h.trans (mul_nonpos_of_nonpos_of_nonneg neg a.nonneg))
        rw [ite_eq_left rpos, Int.cast_min]
        apply min_le_of_right_le
        apply le_of_mul_le_mul_right _ (Int.cast_pos (R:=ℝ) |>.mpr rpos)
        have e := floor_le (G*t*scale) R rpos
        rw [Int.cast_mul,Int.cast_mul] at e
        exact e.trans (h.trans_eq (mul_comm _ _))
    · simpa using a.nonneg
  · split
    · rename_i rneg
      rw [Int.cast_min]
      refine le_min (a.upper.trans hi') ?_
      have small : i*i < t*scale := by
        unfold R rate at rneg
        nlinarith
      have lin := a.linear ht ht' hi' hj hs small
      have neg : 0 < -R := by omega
      have e := ceil_ge (-G*t*scale) (-R) neg
      apply le_of_mul_le_mul_right _ (Int.cast_pos (R:=ℝ) |>.mpr neg)
      refine le_trans ?_ e
      rw [Int.cast_neg,Int.cast_mul,Int.cast_mul,Int.cast_neg]
      change (G:ℝ)*t*(scale:ℝ) ≤ (R:ℝ)*ξ at lin
      linarith only [lin]
    · exact a.upper.trans hi'

/-- The last rectangle test in Section 8, including both endpoints. -/
theorem capacity {p a x z t A P X Z B : ℝ}
    (hx : 0 ≤ x) (hxp : x ≤ p) (hz : 0 ≤ z)
    (he : t*S ≤ a*x + p*z - x*z)
    (ha : a ≤ A) (hp : p ≤ P) (hX : X ≤ x) (hZ : Z ≤ z) (hs : x+z ≤ B) :
    t*S ≤ max (A*X+(P-X)*(B-X)) (A*(B-Z)+(P-(B-Z))*Z) := by
  have hcap : t*S ≤ A*x+(P-x)*(B-x) := by
    have bd := mul_le_mul (sub_le_sub_right hp x) (show z ≤ B-x by linarith)
      hz (show 0 ≤ P-x by linarith)
    linarith only [he,bd,mul_le_mul_of_nonneg_right ha hx]
  have hu : x ≤ B-Z := by linarith
  rcases le_total (A-P-B+x+X) 0 with h|h
  · apply le_max_of_le_left
    linarith only [hcap,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hX) h]
  · apply le_max_of_le_right
    have g : 0 ≤ A-P-B+(B-Z)+x := by linarith
    linarith only [hcap, mul_nonneg (sub_nonneg.mpr hu) g]

end BinaryMM.Check
