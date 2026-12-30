import BinaryMM.ReuseLimit
import BinaryMM.System

/-! Both projections and the area and weight bounds for the strips. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

variable {n : ℕ}

theorem strip_area {E : Space n} {W V : Plane n} (hw : W ≤ colSpan E) (hv : V ≤ rowSpan E)
    (he : E ≤ columns W ⊔ rows V) :
    finrank F₂ E + finrank F₂ W * finrank F₂ V ≤
      finrank F₂ W * finrank F₂ (rowSpan E) + finrank F₂ (colSpan E) * finrank F₂ V := by
  let L := columns W ⊓ rows (rowSpan E)
  let R := columns (colSpan E) ⊓ rows V
  have left : columns W ≤ columns (colSpan E) := fun _ h x => hw (h x)
  have right : rows V ≤ rows (rowSpan E) := fun _ h x => hv (h x)
  have sup : E ≤ L ⊔ R := by
    intro A ha
    obtain ⟨B,hb,C,hc,eq⟩ := Submodule.mem_sup.mp (he ha)
    refine Submodule.mem_sup.mpr ⟨B,⟨hb,?_⟩,C,⟨?_,hc⟩,eq⟩
    · have h := (rows (rowSpan E)).sub_mem (row_mem ha) (right hc)
      rwa [← eq,add_sub_cancel_right] at h
    · have h := (columns (colSpan E)).sub_mem (col_mem ha) (left hb)
      rwa [← eq,add_sub_cancel_left] at h
  have inf : columns W ⊓ rows V ≤ L ⊓ R :=
    fun _ h => ⟨⟨h.1,right h.2⟩,⟨left h.1,h.2⟩⟩
  rw [← rectangle_dim,← rectangle_dim,← rectangle_dim]
  exact (Nat.add_le_add (Submodule.finrank_mono sup) (Submodule.finrank_mono inf)).trans_eq
    (Submodule.finrank_sup_add_finrank_inf_eq L R)

theorem Route.width_mono (r : Route) {W V : ∀ n, Plane n} (h : ∀ n, W n ≤ V n) :
    r.width W ≤ r.width V :=
  le_of_tendsto_of_tendsto' (r.width_lim W) (r.width_lim V)
    fun n => div_le_div_of_nonneg_right (Nat.cast_le.mpr (Submodule.finrank_mono (h n))) (Nat.cast_nonneg _)

namespace Series
variable {k : ℝ} (s : Series k)

theorem projection (hk : k ≤ 0.556) (c γ : ℝ) :
    Projection k s.h s.t s.p s.r s.flip.t ⟨s.a,s.g,s.y,c,γ⟩ := by
  constructor
  · exact ⟨s.t_row,s.path.width_le _,s.g_nonneg,s.path.area_nonneg _,
      show s.a+s.g+s.y = 1 by unfold g; ring⟩
  · have eq : s.g+s.y = 1-s.a := by unfold g; ring
    change (1+s.g+s.y)*s.y ≤ (k+s.t)*(s.g+s.y)
    rw [add_assoc,eq,mul_comm (k+s.t)]
    exact s.Y_cut
  · have eq : s.p+s.r-s.a = s.b := by unfold b r; ring
    exact ⟨(s.positive_r hk).le,s.pr,by rw [eq]; exact s.ab⟩
  · exact s.removed
  · change s.g+s.t+s.r-k ≤ 1-s.p
    rw [show s.g+s.t+s.r-k = s.hp by unfold r m; ring]
    exact s.hp_le
  · exact s.full_reuse

theorem mean_lim :
    Tendsto (fun n => meanRank (s.z n).T / n) s.path.F (𝓝 (s.x+s.zeta)) := by
  have he := (Stable.stability _ (fun n => (s.z n).clean)).2.2.2.mono_left s.path.far
  have h := ((s.path.width_lim (fun n => (s.z n).W)).add
    (s.path.width_lim (fun n => (s.z n).V))).sub he
  rw [sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by
    simp only [lin,dimP,add_div,sub_div,Frame.W,Frame.V,Frame.T]
    ring

theorem width_sum : s.x + s.zeta ≤ (s.p+s.r)/2 := by
  have van : Tendsto (fun n : ℕ => 4 / Real.sqrt n) s.path.F (𝓝 0) :=
    (tendsto_const_nhds (x:=(4:ℝ))).div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.mono_left s.path.far))
  have e : s.t + 2*(s.x+s.zeta) - 0 ≤ s.m := by
    apply le_of_tendsto_of_tendsto (((s.path.area_lim (fun n => (s.z n).T)).add
      (s.mean_lim.const_mul 2)).sub van) s.m_lim
    filter_upwards [s.path.large] with n hn
    have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
    have eq : (n:ℝ) / Real.sqrt n = Real.sqrt n := by
      rw [div_eq_iff (Real.sqrt_pos.mpr pos).ne',Real.mul_self_sqrt pos.le]
    have w := (s.z n).leftShort.weight_bound
    simp only [quad,dimM]
    rw [show 4/Real.sqrt n = 4*((n:ℝ)/Real.sqrt n)/n by field_simp, eq]
    field_simp
    linarith only [w]
  unfold r
  linarith

theorem capacity : s.t ≤ s.a*s.x+s.p*s.zeta-s.x*s.zeta := by
  rw [le_sub_iff_add_le,mul_comm s.a]
  apply le_of_tendsto_of_tendsto ((s.path.area_lim (fun n => (s.z n).T)).add
    ((s.path.width_lim (fun n => (s.z n).W)).mul (s.path.width_lim (fun n => (s.z n).V))))
    (((s.path.width_lim (fun n => (s.z n).W)).mul (s.path.width_lim (fun n => (s.z n).U))).add
      ((s.path.width_lim (fun n => (s.z n).P)).mul (s.path.width_lim (fun n => (s.z n).V))))
  filter_upwards [s.path.large] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  simp only [quad,dimM,lin,dimP]
  field_simp
  rw [mul_comm (finrank F₂ (s.z n).V:ℝ) (finrank F₂ (s.z n).P:ℝ)]
  exact_mod_cast strip_area (s.z n).clean.col (s.z n).clean.row (s.z n).clean.strips

theorem strips : s.x ≤ s.p ∧ s.zeta ≤ s.a ∧ s.x+s.zeta ≤ (s.p+s.r)/2 ∧
    s.t ≤ s.a*s.x+s.p*s.zeta-s.x*s.zeta :=
  ⟨s.path.width_mono (fun n => (s.z n).clean.col),s.path.width_mono (fun n => (s.z n).clean.row),
    s.width_sum,s.capacity⟩
end Series
end
end BinaryMM
