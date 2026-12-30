import BinaryMM.Cut

/-! A common limiting procedure for bounded parameters. The ultrafilter
    refines the filter of a sequence realizing the lower limit. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

structure Route where
  U : Ultrafilter ℕ
  far : U.toFilter ≤ atTop

def quad (m : ℕ → ℕ) (n : ℕ) := (m n:ℝ)/(n:ℝ)^2
def lin (m : ℕ → ℕ) (n : ℕ) := (m n:ℝ)/n
def dimM (G : ∀ n, Space n) (n : ℕ) := finrank F₂ (G n)
def dimP (W : ∀ n, Plane n) (n : ℕ) := finrank F₂ (W n)

namespace Route
variable (r : Route)

abbrev F := r.U.toFilter
def area (G : ∀ n, Space n) := limUnder r.F (quad (dimM G))
def width (W : ∀ n, Plane n) := limUnder r.F (lin (dimP W))

theorem common {f : ℕ → ℝ} (h : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) :
    Tendsto f r.F (𝓝 (limUnder r.F f)) := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds (Ultrafilter.map f r.U)
    (s := Set.Icc (0:ℝ) 1) (by
      rw [Ultrafilter.coe_map,le_principal_iff]
      exact mem_map.mpr (Eventually.of_forall h))
  have hh : Tendsto f r.F (𝓝 x) := hx
  rwa [hh.limUnder_eq]

theorem area_lim (G : ∀ n, Space n) :
    Tendsto (quad (dimM G)) r.F (𝓝 (r.area G)) := by
  refine r.common fun n => ⟨by unfold quad; positivity,?_⟩
  have he := (G n).finrank_le
  simp only [finrank_matrix,Fintype.card_fin,finrank_self,mul_one] at he
  by_cases hn : n=0
  · simp [quad,hn]
  rw [quad,dimM,div_le_iff₀ (by positivity : 0 < (n:ℝ)^2),one_mul,sq]
  exact_mod_cast he

theorem width_lim (W : ∀ n, Plane n) :
    Tendsto (lin (dimP W)) r.F (𝓝 (r.width W)) := by
  refine r.common fun n => ⟨by unfold lin; positivity,?_⟩
  by_cases hn : n=0
  · simp [lin,hn]
  rw [lin,dimP,div_le_iff₀ (by positivity : 0 < (n:ℝ)),one_mul]
  exact_mod_cast dim_plane (W n)

theorem large : ∀ᶠ n in r.F, 1 ≤ n := r.far (eventually_ge_atTop 1)

theorem area_nonneg (G : ∀ n, Space n) : 0 ≤ r.area G :=
  ge_of_tendsto' (r.area_lim G) (fun _ => by unfold quad; positivity)

theorem width_nonneg (W : ∀ n, Plane n) : 0 ≤ r.width W :=
  ge_of_tendsto' (r.width_lim W) (fun _ => by unfold lin; positivity)

theorem width_le (W : ∀ n, Plane n) : r.width W ≤ 1 := by
  apply le_of_tendsto (r.width_lim W)
  filter_upwards [r.large] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  rw [lin,dimP,div_le_one pos]
  exact_mod_cast dim_plane (W n)

theorem transpose_lim (G : ∀ n, Space n) :
    Tendsto (quad (dimM fun n => transSpace (G n))) r.F (𝓝 (r.area G)) := by
  refine (r.area_lim G).congr' (Eventually.of_forall fun i => ?_)
  simp only [quad,dimM,trans_dim]

theorem perp_lim (W : ∀ n, Plane n) :
    Tendsto (lin (dimP fun n => perp (W n))) r.F (𝓝 (1-r.width W)) := by
  refine ((tendsto_const_nhds (x:=(1:ℝ))).sub (r.width_lim W)).congr' ?_
  filter_upwards [r.large] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  simp only [lin,dimP]
  field_simp
  have he : (finrank F₂ (W n):ℝ) + finrank F₂ (perp (W n)) = n :=
    by exact_mod_cast perp_dim (W n)
  linarith

theorem cap (G : ∀ n, Space n) (W : ∀ n, Plane n)
    (h : ∀ n, dimM G n ≤ n * dimP W n) : r.area G ≤ r.width W := by
  apply le_of_tendsto_of_tendsto (r.area_lim G) (r.width_lim W)
  filter_upwards [r.large] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  unfold quad lin
  field_simp
  simpa only [mul_comm] using Nat.cast_le (α:=ℝ) |>.mpr (h n) |>.trans_eq (Nat.cast_mul _ _)

theorem clean_dim (G : ∀ n, Space n) (a : ∀ n, Stable.Regular (G n)) :
    r.area G = r.area (fun n => (a n).G) := by
  have t := (Stable.stability G a).1.mono_left r.far
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique ((r.area_lim G).sub (r.area_lim (fun n => (a n).G)))
  simpa only [quad,dimM,sub_div] using t

end Route
end
end BinaryMM
