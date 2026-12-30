import BinaryMM.TupleAverage

/-! Both upper strip bounds from the average count and simultaneous
    stability of the cleaned restriction. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

open Stable
variable {n : ℕ}

def transposeEquiv (E : Space n) : E ≃ transSpace E where
  toFun B := ⟨B.valᵀ,trans_mem.mpr (by rw [transpose_transpose]; exact B.property)⟩
  invFun B := ⟨B.valᵀ,trans_mem.mp B.property⟩
  left_inv B := Subtype.ext (transpose_transpose _)
  right_inv B := Subtype.ext (transpose_transpose _)

theorem sample_swap (E : Space n) (d : ℕ) :
    sampleRows d E = sampleWidth d (transSpace E) :=
  Fintype.expect_equiv (Equiv.piCongrRight (fun _ : Fin d => transposeEquiv E)) _ _ (fun _ => rfl)

theorem mean_swap (E : Space n) : meanRank E = meanRank (transSpace E) := by
  apply Fintype.expect_equiv (transposeEquiv E)
  intro x
  change (x.val.rank:ℝ) = x.valᵀ.rank
  rw [rank_transpose]

namespace Stable

theorem error_top : Tendsto (fun n : ℕ => ((2:ℝ)^size n+1)/n) atTop (𝓝 0) := by
  have top := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop top)
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith
  have h : (2:ℝ)^size n ≤ Real.sqrt n := by
    apply (Real.le_sqrt (by positivity) pos.le).mpr
    rw [sq]
    exact_mod_cast (Nat.mul_le_mul (size_bound hn) (size_bound hn)).trans (Nat.sqrt_le n)
  have he : 1 ≤ (2:ℝ)^size n := one_le_pow₀ (by norm_num)
  change _ ≤ 2 / Real.sqrt n
  rw [div_le_div_iff₀ pos (Real.sqrt_pos.mpr pos)]
  nlinarith only [Real.sq_sqrt pos.le, mul_le_mul_of_nonneg_right
    (show (2:ℝ)^size n+1 ≤ 2*Real.sqrt n by linarith) (Real.sqrt_nonneg n)]

theorem rate_top : Tendsto (fun n => 1-1/(2:ℝ)^size n) atTop (𝓝 1) := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp size_top
  simpa only [sub_zero,Function.comp_apply] using ((tendsto_const_nhds (x:=(1:ℝ))).sub
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop h))

end Stable

theorem Route.upper (r : Route) {E : ∀ n, Space n} {W V : ∀ n, Plane n}
    {ι : ℕ → Type} [∀ n, Fintype (ι n)] {m p : ℝ} (g : ∀ n, Restricted (E n) (ι n))
    (strip : ∀ n, E n ≤ columns (W n) ⊔ rows (V n))
    (len : Tendsto (quad fun n => Fintype.card (ι n)) r.F (𝓝 m))
    (mean : Tendsto (fun n => meanRank (E n) / n) r.F (𝓝 (r.width W+r.width V)))
    (samples : Tendsto (fun n => sampleWidth (size n) (E n) / n) r.F (𝓝 p)) :
    r.width W ≤ m - p - r.area E := by
  have bound : 2*1*(r.width W+r.width V)+p+r.area E ≤
      m+0+r.width W+2*r.width V := by
    apply le_of_tendsto_of_tendsto
      (((((rate_top.mono_left r.far).const_mul 2).mul mean).add samples).add (r.area_lim E))
      (((len.add (error_top.mono_left r.far)).add (r.width_lim W)).add
        ((r.width_lim V).const_mul 2))
    filter_upwards [r.large] with n hn
    have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
    have h := (g n).average_count (strip n) (size n)
    simp only [quad,lin,dimM,dimP]
    field_simp
    linarith only [h]
  linarith

namespace Series
variable {k : ℝ} (s : Series k)

theorem sample_p : Tendsto (fun n => sampleWidth (size n) (s.z n).T / n) s.path.F (𝓝 s.p) := by
  have he := (Stable.stability _ (fun n => (s.z n).clean)).2.1.mono_left s.path.far
  have h := (s.path.width_lim (fun n => (s.z n).P)).sub he
  rw [sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by
    simp only [lin,dimP,sub_div,Frame.P,Frame.T,sub_sub_cancel]

theorem sample_a : Tendsto (fun n => sampleWidth (size n) (transSpace (s.z n).T) / n)
    s.path.F (𝓝 s.a) := by
  have he := (Stable.stability _ (fun n => (s.z n).clean)).2.2.1.mono_left s.path.far
  have h := (s.path.width_lim (fun n => (s.z n).U)).sub he
  rw [sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by
    simp only [lin,dimP,sub_div,Frame.U,Frame.T,sub_sub_cancel,sample_swap]

theorem x_le : s.x ≤ s.r :=
  s.path.upper (ι:=fun n => (s.z n).J) (E:=fun n => (s.z n).T)
    (W:=fun n => (s.z n).W) (V:=fun n => (s.z n).V)
    (fun n => (s.z n).leftShort) (fun n => (s.z n).clean.strips) s.m_lim s.mean_lim s.sample_p

theorem z_le : s.zeta ≤ s.b := by
  have hm := s.mean_lim
  rw [add_comm] at hm
  have e := s.path.upper (ι:=fun n => (s.z n).J) (E:=fun n => transSpace (s.z n).T)
    (W:=fun n => (s.z n).V) (V:=fun n => (s.z n).W)
    (fun n => (s.z n).rightShort) (fun n => strip_transpose (s.z n).clean.strips)
    s.m_lim (hm.congr' (Eventually.of_forall fun n => by rw [mean_swap])) s.sample_a
  have eq : s.path.area (fun n => transSpace (s.z n).T) = s.t :=
    (s.path.transpose_lim (fun n => (s.z n).T)).limUnder_eq
  rw [eq] at e
  exact e

theorem col_strip (hk : k ≤ 0.556) : Strip s.t s.r (s.p+s.r-s.a) (s.x+s.zeta) s.x := by
  rw [show s.p+s.r-s.a = s.b by unfold r b; ring]
  exact ⟨s.positive_r hk,s.path.width_nonneg _,s.x_le,s.left_either hk⟩

theorem row_strip (hk : k ≤ 0.556) : Strip s.t (s.p+s.r-s.a) s.r (s.x+s.zeta) s.zeta := by
  rw [show s.p+s.r-s.a = s.b by unfold r b; ring]
  exact ⟨s.positive_b hk,s.path.width_nonneg _,s.z_le,s.right_either hk⟩

end Series
end
end BinaryMM
