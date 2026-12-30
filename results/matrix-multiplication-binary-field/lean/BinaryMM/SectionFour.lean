import BinaryMM.Costs

/-! Equations (4.1) through (4.3) and (5.1), on the same sequence of
    binary formulas and their two restrictions. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

namespace Series
variable {k : ℝ} (s : Series k)

theorem support : (1+s.p)*s.t ≤ s.p*(k+s.h) := by
  exact Koszul.single (N:=id) (G:=fun n => (s.z n).T) (W:=fun n => (s.z n).P)
    (ι:=fun n => (s.z n).ι) s.throughI (fun _ _ h => col_mem h) (tendsto_id.mono_left s.path.far)
    (s.path.area_lim _) s.I_cost (s.path.width_lim _)

theorem H_cut : (2-s.p)*s.h ≤ (1-s.p)*(k+s.t+s.flip.t-s.flip.p) := by
  rw [show 2-s.p = 1+(1-s.p) by ring]
  exact Koszul.single (N:=id) (G:=fun n => transSpace (s.z n).H)
    (W:=fun n => perp (s.z n).P)
    (ι:=fun n => ((s.z n).f.removeS (s.flip.z n).T).kept)
    s.cutH (fun n => (s.z n).f.H_cols (s.z n).sub) (tendsto_id.mono_left s.path.far)
    (s.path.transpose_lim (fun n => (s.z n).H)) s.H_cost (s.path.perp_lim _)

theorem Y_cut : (1+(1-s.a))*s.y ≤ (1-s.a)*(k+s.t) :=
  Koszul.single (N:=id) (G:=fun n => transSpace (s.z n).Y)
    (W:=fun n => perp (s.z n).U) (ι:=fun n => (s.z n).σ) s.throughY
    (fun n => (s.z n).f.Y_cols (s.z n).sub) (tendsto_id.mono_left s.path.far)
    (s.path.transpose_lim (fun n => (s.z n).Y)) s.Y_cost (s.path.perp_lim _)

theorem H_upper : s.h ≤ 1-s.p := by
  have he := s.path.cap (fun n => transSpace (s.z n).H)
    (fun n => perp (s.z n).P) (fun n => by
      rw [dimM,dimP,trans_dim]
      have h := (s.z n).f.H_size (s.z n).sub
      have e := congrArg (n * ·) (perp_dim (s.z n).P)
      rw [mul_add] at e
      rw [sq] at h
      exact Nat.le_of_add_le_add_right ((h.trans_eq e.symm).trans_eq (add_comm _ _)))
  unfold Route.area Route.width at he
  rw [(s.path.transpose_lim (fun n => (s.z n).H)).limUnder_eq,
    (s.path.perp_lim (fun n => (s.z n).P)).limUnder_eq] at he
  exact he

theorem t_col : s.t ≤ s.p := s.path.cap _ _ (fun n => cols_cap (s.z n).T)
theorem t_row : s.t ≤ s.a := s.path.cap _ _ (fun n => rows_cap (s.z n).T)

theorem H_other : s.h ≤ 1-s.flip.p := by simpa only [flip_h] using s.flip.H_upper

theorem support_other : (1+s.flip.p)*s.flip.t ≤ s.flip.p*(k+s.h) := by
  simpa only [flip_h] using s.flip.support

theorem H_cut_other : (2-s.flip.p)*s.h ≤ (1-s.flip.p)*(k+s.t+s.flip.t-s.p) := by
  have he := s.flip.H_cut
  rw [flip_h,flip_flip,add_right_comm k] at he
  exact he

end Series

/-- A rank counterexample would supply actual cleaned spaces satisfying
    the first six fields of Limits. No matrix hypothesis is supplied. -/
theorem section_four (bad : ¬ Target F₂) :
    ∃ (R k : ℝ) (s : Series k), 3 ≤ R ∧ R ≤ 389/125 ∧ k = R/2-1 ∧
      (0 ≤ k ∧ 0 ≤ s.flip.t ∧ s.flip.t ≤ s.t ∧ s.t ≤ s.p ∧ s.flip.t ≤ s.flip.p ∧
        s.p ≤ 1 ∧ s.flip.p ≤ 1) ∧
      (0 ≤ s.h ∧ s.h ≤ 1-s.p ∧ s.h ≤ 1-s.flip.p) ∧
      1 ≤ k+s.t+s.flip.t ∧
      ((1+s.p)*s.t ≤ s.p*(k+s.h) ∧ (1+s.flip.p)*s.flip.t ≤ s.flip.p*(k+s.h)) ∧
      (2-s.p)*s.h ≤ (1-s.p)*(k+s.t+s.flip.t-s.flip.p) ∧
      (2-s.flip.p)*s.h ≤ (1-s.flip.p)*(k+s.t+s.flip.t-s.p) := by
  obtain ⟨R,k,s,lo,hi,hk,orient⟩ := Series.of_failure bad
  exact ⟨R,k,s,lo,hi,hk,
    ⟨by linarith,s.flip.path.area_nonneg _,orient,s.t_col,s.flip.t_col,s.path.width_le _,
      s.flip.path.width_le _⟩,
    ⟨s.path.area_nonneg _,s.H_upper,s.H_other⟩,s.slice_bound,⟨s.support,s.support_other⟩,
    s.H_cut,s.H_cut_other⟩

end
end BinaryMM
