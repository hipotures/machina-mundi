import BinaryMM.Reuse

/-! A uniform recovery estimate for Sections 5 and 7.1.
    The fraction δ of surplus coordinates is charged only once. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

namespace Frame
variable {n : ℕ} (a : Frame n) (E : Space n)

abbrev dropE := a.f.I.outDel E
abbrev afterE := a.f.I.after (a.dropE E)
abbrev surplusE := a.f.I.surplus (a.dropE E)
abbrev restored := (a.dropE E).kept ⊕ a.f.I.pivotSet (a.dropE E)
abbrev reduced := a.f.I.reduce (a.dropE E) a.flip.T

theorem delta_count : Fintype.card (a.surplusE E) + finrank F₂ (a.afterE E) =
    Fintype.card (a.dropE E).removed + finrank F₂ a.H :=
  a.f.I.surplus_count (a.dropE E)

def onReduced : Restricted (a.reduced E) (a.restored E) :=
  (a.f.I.recovered (a.dropE E)).swap.toRestricted _ (a.f.recovered_valid _ a.flip.sub)

theorem restore_budget : budget (a.onReduced E) + Fintype.card (a.surplusE E) + n^2 =
    Fintype.card a.ι + finrank F₂ a.H := by
  have he := budget_eq (a.onReduced E)
  change _ = _ + finrank F₂ (nulls (fun i => preT ((a.f.I.recovered (a.dropE E)).a i))) at he
  rw [nulls_trans,trans_dim] at he
  erw [a.f.I.recovered_null (a.dropE E)] at he
  have hc : Fintype.card (a.restored E) + Fintype.card (a.surplusE E) = Fintype.card a.ι :=
    a.f.I.recovered_count _
  change _ = _ + finrank F₂ (nulls a.f.I.a)
  omega

theorem version (sub : E ≤ a.T) : a.f.I.Valid E := fun A B X h => a.valid A B X (sub h)

theorem reverse_estimate (sub : E ≤ a.T) :
    ∃ B : Space n, B ≤ a.reduced E ∧
      finrank F₂ a.flip.T ≤ Fintype.card (a.surplusE E) + n + finrank F₂ B ∧
      finrank F₂ (a.afterE E) ≤ finrank F₂ (perp (colSpan B)) * finrank F₂ (perp (colSpan E)) := by
  obtain ⟨B,hb,hc,hw⟩ := a.f.prune_recovered (a.dropE E) a.flip.sub
  exact ⟨B,hb,hc,rectangle_cap hw (a.version E sub).projected.kills⟩

end Frame

namespace Series
variable {k : ℝ} (s : Series k) (E : ∀ n, Space n)

def afterE := s.path.area (fun n => (s.z n).afterE (E n))
def colE := s.path.width (fun n => colSpan (E n))
def rowE := s.path.width (fun n => rowSpan (E n))
def delta := 1-s.y-s.rowE E+s.h-s.afterE E

theorem delta_lim (sub : ∀ n, E n ≤ (s.z n).T) :
    Tendsto (quad fun n => Fintype.card ((s.z n).surplusE (E n))) s.path.F (𝓝 (s.delta E)) := by
  refine (((((tendsto_const_nhds (x:=(1:ℝ))).sub (s.path.area_lim (fun n => (s.z n).Y))).sub
      (s.path.width_lim (fun n => rowSpan (E n)))).add
      (s.path.area_lim (fun n => (s.z n).H))).sub
      (s.path.area_lim (fun n => (s.z n).afterE (E n)))).congr' ?_
  filter_upwards [s.path.large] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have he : (Fintype.card ((s.z n).surplusE (E n)):ℝ) + finrank F₂ ((s.z n).afterE (E n)) =
      (Fintype.card ((s.z n).dropE (E n)).removed:ℝ) + finrank F₂ (s.z n).H :=
    by exact_mod_cast (s.z n).delta_count (E n)
  have hc : (Fintype.card ((s.z n).dropE (E n)).removed:ℝ) + finrank F₂ (s.z n).Y +
      n*(finrank F₂ (rowSpan (E n)):ℝ) = (n:ℝ)^2 :=
    by exact_mod_cast ((s.z n).version (E n) (sub n)).out_count
  simp only [quad,lin,dimM,dimP]
  field_simp
  linarith only [he,hc]

theorem delta_nonneg (sub : ∀ n, E n ≤ (s.z n).T) : 0 ≤ s.delta E :=
  ge_of_tendsto' (s.delta_lim E sub) fun _ => by unfold quad; positivity

theorem restore_cost (sub : ∀ n, E n ≤ (s.z n).T) :
    Tendsto (quad fun n => budget ((s.z n).onReduced (E n))) s.path.F (𝓝 (k+s.h-s.delta E)) := by
  have h := (((s.inactive.add (s.path.area_lim (fun n => (s.z n).H))).sub
    (tendsto_const_nhds (x:=(1:ℝ)))).sub (s.delta_lim E sub))
  rw [show ∀ x : ℝ, 1+k+x-1 = k+x by intro; ring] at h
  refine h.congr' ?_
  filter_upwards [s.path.large] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have he : (budget ((s.z n).onReduced (E n)):ℝ) + Fintype.card ((s.z n).surplusE (E n)) +
      (n:ℝ)^2 = (Fintype.card (s.z n).ι:ℝ) + finrank F₂ (s.z n).H :=
    by exact_mod_cast (s.z n).restore_budget (E n)
  simp only [quad,dimM]
  field_simp
  linarith only [he]

end Series
end
end BinaryMM
