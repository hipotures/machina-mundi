import BinaryMM.Capacity

/-! A projection estimate for an arbitrary sequence of trilinear lists.
    The second variable can be restricted to a small subspace. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

namespace Route
variable (r : Route)

def cols (E : ∀ n, Space n) := r.width (fun n => colSpan (E n))
def rowsOf (E : ∀ n, Space n) := r.width (fun n => rowSpan (E n))

theorem cols_le (E : ∀ n, Space n) : r.cols E ≤ 1 := r.width_le _
theorem cols_nn (E : ∀ n, Space n) : 0 ≤ r.cols E := r.width_nonneg _

theorem rows_sub {E : ∀ n, Space n} {V : ∀ n, Plane n} (h : ∀ n, E n ≤ rows (V n)) :
    r.rowsOf E ≤ r.width V := r.width_mono (fun n => Stable.rows_le (h n))

theorem kill_bound {E H : ∀ n, Space n} (h : ∀ n, H n ≤ killers (E n)) :
    r.area H ≤ 1 - r.cols E := by
  rw [le_sub_iff_add_le]
  apply le_of_tendsto ((r.area_lim H).add (r.width_lim (fun n => colSpan (E n))))
  filter_upwards [r.large] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have he : (finrank F₂ (H n):ℝ) + n*(finrank F₂ (colSpan (E n)):ℝ) ≤ (n:ℝ)^2 :=
    by exact_mod_cast (Nat.add_le_add_right (Submodule.finrank_mono (h n)) _).trans_eq (killers_dim (E n))
  simp only [quad,lin,dimM,dimP]
  field_simp
  linarith only [he]

variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] {l y : ℝ} {E : ∀ n, Space n}
  (z : ∀ n, Terms n (ι n))

theorem out_length (valid : ∀ n, (z n).Valid (E n))
    (length : Tendsto (quad fun n => Fintype.card (ι n)) r.F (𝓝 l))
    (out : Tendsto (quad (dimM fun n => nulls (z n).c)) r.F (𝓝 y)) :
    Tendsto (quad fun n => Fintype.card ((z n).outDel (E n)).kept) r.F
      (𝓝 (l+y+r.rowsOf E-1)) := by
  refine (((length.add out).add (r.width_lim (fun n => rowSpan (E n)))).sub
    (tendsto_const_nhds (x:=(1:ℝ)))).congr' ?_
  filter_upwards [r.large] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have he : (Fintype.card ((z n).outDel (E n)).removed:ℝ) +
      finrank F₂ (nulls (z n).c) + n*(finrank F₂ (rowSpan (E n)):ℝ) = (n:ℝ)^2 :=
    by exact_mod_cast (valid n).out_count
  have hc : (Fintype.card ((z n).outDel (E n)).kept:ℝ) +
      Fintype.card ((z n).outDel (E n)).removed = Fintype.card (ι n) :=
    by exact_mod_cast ((z n).outDel (E n)).total
  simp only [quad,lin,dimM,dimP]
  field_simp
  linarith only [he,hc]

def post := r.area (fun n => nulls ((z n).projected (E n)).a)

theorem projected_bound (valid : ∀ n, (z n).Valid (E n))
    (length : Tendsto (quad fun n => Fintype.card (ι n)) r.F (𝓝 l))
    (out : Tendsto (quad (dimM fun n => nulls (z n).c)) r.F (𝓝 y)) :
    (1+r.cols E)*r.area E ≤ r.cols E * (l+y+r.rowsOf E-2+r.post (E:=E) z) := by
  let g := fun n => ((z n).projected (E n)).toRestricted (E n) (valid n).projected
  have len := r.out_length z valid length out
  rw [show l+y+r.rowsOf E-1 = 1+(l+y+r.rowsOf E-2) by ring] at len
  have cost := Route.cost_lim (r:=r) g len (r.area_lim (fun n => nulls ((z n).projected (E n)).a))
  exact Koszul.single (N:=id) (G:=E) (W:=fun n => colSpan (E n))
    (ι:= fun n => ((z n).outDel (E n)).kept) g (fun _ _ h => col_mem h)
    (tendsto_id.mono_left r.far) (r.area_lim _) cost (r.width_lim _)

theorem out_bound (valid : ∀ n, (z n).Valid (E n))
    (length : Tendsto (quad fun n => Fintype.card (ι n)) r.F (𝓝 l))
    (out : Tendsto (quad (dimM fun n => nulls (z n).c)) r.F (𝓝 y)) :
    (1+r.cols E)*r.area E ≤ r.cols E * (l+y+r.rowsOf E-1-r.cols E) := by
  apply (r.projected_bound z valid length out).trans
  apply mul_le_mul_of_nonneg_left _ (r.cols_nn E)
  have h : r.post (E:=E) z ≤ 1 - r.cols E :=
    r.kill_bound (fun n => (valid n).projected.kills)
  linarith

end Route
end
end BinaryMM
