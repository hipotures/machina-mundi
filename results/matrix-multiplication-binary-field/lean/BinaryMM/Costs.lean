import BinaryMM.Series

/-! Limit of the number of terms minus the first-list rank on
    each of the three restrictions used in Sections 4 and 5. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

theorem budget_eq {n : ℕ} {G : Space n} {ι : Type} [Fintype ι] (g : Restricted G ι) :
    budget g + n^2 = Fintype.card ι + finrank F₂ (nulls g.left) := by
  have bound : listRank g.left ≤ Fintype.card ι := by
    have e := (LinearMap.range (LinearMap.pi g.left)).finrank_le
    rw [finrank_pi] at e
    exact e
  have h := nulls_dim g.left
  unfold budget
  omega

theorem Route.cost_lim {r : Route} {v u : ℝ} {ι : ℕ → Type} [∀ n, Fintype (ι n)]
    {G : ∀ n, Space n} (g : ∀ n, Restricted (G n) (ι n))
    (length : Tendsto (quad fun n => Fintype.card (ι n)) r.F (𝓝 (1+v)))
    (ker : Tendsto (quad (dimM fun n => nulls (g n).left)) r.F (𝓝 u)) :
    Tendsto (quad fun n => budget (g n)) r.F (𝓝 (v+u)) := by
  have t := (length.add ker).sub (tendsto_const_nhds (x:=(1:ℝ)))
  rw [show 1+v+u-1 = v+u by ring] at t
  refine t.congr' ?_
  filter_upwards [r.large] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have he : (budget (g n):ℝ) + (n:ℝ)^2 =
      (Fintype.card (ι n):ℝ) + finrank F₂ (nulls (g n).left) := by
    exact_mod_cast budget_eq (g n)
  simp only [quad,dimM]
  field_simp
  linarith

namespace Series
variable {k : ℝ} (s : Series k)

abbrev throughI (n : ℕ) := (s.z n).f.restrict (s.z n).T (s.z n).sub
abbrev throughY (n : ℕ) := (s.z n).f.onY
abbrev cutH (n : ℕ) := (s.z n).f.cutH (s.flip.z n).sub

theorem I_cost : Tendsto (quad fun n => budget (s.throughI n)) s.path.F (𝓝 (k+s.h)) :=
  Route.cost_lim s.throughI s.inactive (s.path.area_lim (fun n => (s.z n).H))

theorem Y_cost : Tendsto (quad fun n => budget (s.throughY n)) s.path.F (𝓝 (k+s.t)) :=
  Route.cost_lim s.throughY s.active s.raw_lim

theorem upper_raw :
    Tendsto (quad (dimM fun n => columns (s.z n).P ⊓ (s.z n).f.raw)) s.path.F (𝓝 s.t) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (s.path.area_lim (fun n => (s.z n).T)) s.raw_lim
  · intro n
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact Nat.cast_le.mpr (Submodule.finrank_mono
      (le_inf (fun _ hx => col_mem hx) (s.z n).sub))
  · intro n
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Submodule.finrank_mono inf_le_right)) (sq_nonneg _)

theorem H_cost :
    Tendsto (quad fun n => budget (s.cutH n)) s.path.F (𝓝 (k+s.t+s.flip.t-s.flip.p)) := by
  have h := (((s.active.add s.raw_lim).add s.flip.upper_raw).sub
    (tendsto_const_nhds (x:=(1:ℝ)))).sub (s.flip.path.width_lim (fun n => (s.flip.z n).P))
  have eq : 1+k+s.t+s.flip.t-1 = k+s.t+s.flip.t := by ring
  rw [eq] at h
  refine h.congr' ?_
  filter_upwards [s.path.large] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have he : (budget (s.cutH n):ℝ) + (n:ℝ)^2 + n*(finrank F₂ (s.flip.z n).P:ℝ) =
      (Fintype.card (s.z n).σ:ℝ) + finrank F₂ (s.z n).f.raw +
      finrank F₂ ↥(columns (s.flip.z n).P ⊓ (s.flip.z n).f.raw) := by
    exact_mod_cast (s.z n).f.cutH_budget (s.flip.z n).sub
  simp only [quad,lin,dimM,dimP]
  field_simp
  linarith only [he]

end Series
end
end BinaryMM
