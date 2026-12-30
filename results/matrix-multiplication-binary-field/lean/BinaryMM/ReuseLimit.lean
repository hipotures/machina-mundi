import BinaryMM.Recovery

/-! Equation (5.3) for arbitrary subspaces of the cleaned kernel.
    Clearing the denominator also covers vanishing support widths. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

namespace Frame
variable {n : ℕ} (a : Frame n) (E B : Space n)
def restoredOn (hb : B ≤ a.reduced E) : Restricted B (a.restored E) :=
  (a.f.I.recovered (a.dropE E)).swap.toRestricted _ fun A X Z hx =>
    a.f.recovered_valid _ a.flip.sub A X Z (hb hx)
end Frame

namespace Series
variable {k : ℝ} (s : Series k) (E : ∀ n, Space n)

theorem half : 2*s.t ≤ k+s.h := by
  have t0 : 0 ≤ s.t := s.path.area_nonneg _
  have p1 : s.p ≤ 1 := s.path.width_le _
  have p0 : 0 ≤ s.p := s.path.width_nonneg _
  by_contra! h
  rcases p0.eq_or_lt with hp|hp
  · have hs : s.h ≤ 1 := by linarith [s.H_upper]
    have h' : (1+s.flip.p)*s.flip.t ≤ s.flip.p*(k+s.h) := s.support_other
    have hu := s.flip.t_col
    have ht := s.t_col
    have h0 : 0 ≤ s.flip.t := s.flip.path.area_nonneg _
    have h1 : s.flip.p ≤ 1 := s.flip.path.width_le _
    have hn : 0 ≤ s.h := s.path.area_nonneg _
    nlinarith [s.slice_bound]
  · nlinarith [s.support,mul_lt_mul_of_pos_left h hp]

theorem recovery_bounds (sub : ∀ n, E n ≤ (s.z n).T) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ s.afterE E ≤ (1-c)*(1-s.colE E) ∧
      (1+c)*max 0 (s.flip.t-s.delta E) ≤ c*(k+s.h-s.delta E) := by
  choose B incl cost box using fun n => (s.z n).reverse_estimate (E n) (sub n)
  let c := s.colE B
  have he : s.flip.t ≤ s.delta E + s.path.area B := by
    have van : Tendsto (fun n : ℕ => 1/(n:ℝ)) s.path.F (𝓝 0) :=
      (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop.mono_left s.path.far)
    have h := ((s.delta_lim E sub).add van).add (s.path.area_lim B)
    rw [add_zero] at h
    apply le_of_tendsto_of_tendsto (s.path.area_lim (fun n => (s.z n).flip.T)) h
    filter_upwards [s.path.large] with n hn
    have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
    have eq : (finrank F₂ (s.z n).flip.T:ℝ) ≤
        (Fintype.card ((s.z n).surplusE (E n)):ℝ) + n + finrank F₂ (B n) :=
      by exact_mod_cast cost n
    simp only [quad,dimM]
    field_simp
    linarith only [eq]
  have hc : 0 ≤ c := s.path.width_nonneg _
  refine ⟨c,hc,s.path.width_le _,?_,?_⟩
  · apply le_of_tendsto_of_tendsto (s.path.area_lim (fun n => (s.z n).afterE (E n)))
      ((s.path.perp_lim (fun n => colSpan (B n))).mul (s.path.perp_lim (fun n => colSpan (E n))))
    filter_upwards [s.path.large] with n hn
    have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
    simp only [quad,lin,dimM,dimP]
    field_simp
    exact_mod_cast box n
  · have small : max 0 (s.flip.t - s.delta E) ≤ s.path.area B :=
      max_le (s.path.area_nonneg _) (by linarith)
    refine (mul_le_mul_of_nonneg_left small (by linarith : 0 ≤ 1+c)).trans ?_
    exact Koszul.single (N:=id) (G:=B) (W:=fun n => colSpan (B n))
      (ι:=fun n => (s.z n).restored (E n)) (fun n => (s.z n).restoredOn (E n) (B n) (incl n))
      (fun _ _ h => col_mem h) (tendsto_id.mono_left s.path.far)
      (s.path.area_lim _) (s.restore_cost E sub) (s.path.width_lim _)

theorem reuse (sub : ∀ n, E n ≤ (s.z n).T) :
    s.afterE E * (k+s.h-s.flip.t) ≤
      (1-s.colE E)*((k+s.h-s.flip.t)-max 0 (s.flip.t-s.delta E)) := by
  obtain ⟨c,hc,_,hb,he⟩ := s.recovery_bounds E sub
  have hu := s.flip.half
  rw [flip_h] at hu
  have u0 : 0 ≤ s.flip.t := s.flip.path.area_nonneg _
  have p1 : s.colE E ≤ 1 := s.path.width_le _
  have hp : max 0 (s.flip.t-s.delta E) ≤ c*(k+s.h-s.flip.t) := by
    rcases le_total (s.flip.t-s.delta E) 0 with h|h
    · rw [max_eq_left h]; exact mul_nonneg hc (by linarith)
    · rw [max_eq_right h] at he ⊢
      linarith only [he]
  refine (mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ k+s.h-s.flip.t)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr p1)]

theorem full_delta : s.delta (fun n => (s.z n).T) = k+s.h-s.t-s.r := by
  change 1-s.y-s.a+s.h-s.hp = _
  unfold r m g
  ring

theorem removed : s.t + s.r ≤ k+s.h := by
  have h := s.delta_nonneg (fun n => (s.z n).T) (fun _ => le_rfl)
  rw [s.full_delta] at h
  linarith

theorem full_reuse : (s.g+s.t+s.r-k)*(k+s.h-s.flip.t) ≤
    (1-s.p)*((k+s.h-s.flip.t)-max 0 (s.flip.t-(k+s.h-s.t-s.r))) := by
  have h := s.reuse (fun n => (s.z n).T) (fun _ => le_rfl)
  rw [s.full_delta] at h
  rw [show s.g+s.t+s.r-k = s.hp by unfold r m; ring]
  exact h

end Series
end
end BinaryMM
