import BinaryMM.Either
import BinaryMM.Gap

/-! The qualitative conclusion at the end of Section 6. This module
    does not import the generated proofs or the numerical certificate. -/
namespace BinaryMM
open Filter Topology
open scoped ENNReal

theorem no_half (s : Series (1/2)) : False := by
  have p0 : 0 ≤ s.p := s.path.width_nonneg _
  have q0 : 0 ≤ s.flip.p := s.path.width_nonneg _
  have a1 : s.a ≤ 1 := s.path.width_le _
  obtain ⟨p,_,_,t,_⟩ := Scalar.rigidity (t:=s.t) (u:=s.flip.t) (h:=s.h)
    p0 (s.path.width_le _) q0 (s.path.width_le _) (s.path.area_nonneg _)
    (by linarith only [s.slice_bound]) (by linarith only [s.support])
    (by linarith only [s.support_other]) (by linarith only [s.H_cut])
    (by linarith only [s.H_cut_other])
  have hr := s.pr
  rw [t,p,one_mul] at hr
  have he : s.r = 1/2-s.g+s.hp-s.t := by unfold Series.r Series.m; ring
  have g : s.g = 0 := by linarith only [s.hp_le,p,hr,he,t,s.g_nonneg]
  have r : s.r = 1/4 := by linarith only [s.hp_le,p,hr,he,t,g]
  have a : s.a = 1 := by
    have e : s.y = 1-s.a := by unfold Series.g at g; linarith
    have h := s.Y_cut
    rw [e,t] at h
    nlinarith [sq_nonneg (1-s.a)]
  have b : s.b = 1/4 := by
    have eq : s.b = s.r+s.p-s.a := by unfold Series.r Series.b; ring
    rw [eq,r,p,a]; norm_num
  have h := s.left_either (by norm_num)
  have w := s.width_sum
  rw [r,p] at w
  rw [r,b,t] at h
  have hx : 0 ≤ s.x := s.path.width_nonneg _
  have hz : 0 ≤ s.zeta := s.path.width_nonneg _
  rcases h with h | ⟨d,pd,hd,e⟩
  · linarith
  have ge : 5/4 ≤ d+1/4/d := by
    rw [← sub_le_iff_le_add',le_div_iff₀ pd]
    nlinarith [mul_nonneg (show 0 ≤ d-1 by linarith) (show 0 ≤ d-1/4 by linarith)]
  linarith only [w,hx,ge,e]

/-- A strict gap independent of any interval computation. -/
theorem strict_gap : ENNReal.ofReal 3 < lowerLimit F₂ := by
  by_contra! h
  have eq := le_antisymm h lower_three
  obtain ⟨N,hN,t⟩ := exists_seq_tendsto_liminf
    (f:=atTop) (u:=fun n => ENNReal.ofReal (ratio n))
  have hi : lowerLimit F₂ ≠ ⊤ := (h.trans_lt ENNReal.ofReal_lt_top).ne
  have lim := (ENNReal.tendsto_toReal hi).comp hN
  rw [eq,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3)] at lim
  have conv : Tendsto (fun i => ratio (N i)) atTop (𝓝 3) :=
    lim.congr' (Eventually.of_forall fun i => ENNReal.toReal_ofReal (by unfold ratio; positivity))
  have s := Series.of_ratio t conv
  rw [show (3:ℝ)/2-1 = 1/2 by norm_num] at s
  exact s.elim no_half

end BinaryMM
