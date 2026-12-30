import BinaryMM.KernelLimit

/-! The final inequality of Lemma 8 follows by applying stability to
    the transposed kernel. We keep the original first list throughout. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

variable {n : ℕ}

def Restricted.onSub {ι : Type} [Fintype ι] {E G : Space n}
    (g : Restricted E ι) (h : G ≤ E) : Restricted G ι where
  left := g.left
  right j := (g.right j).comp (Submodule.inclusion h)
  out := g.out
  correct A B := g.correct A (Submodule.inclusion h B)

theorem Route.rect (r : Route) {E : ∀ n, Space n} {W V : ∀ n, Plane n}
    (s1 : ∀ n, E n ≤ columns (W n)) (s2 : ∀ n, E n ≤ rows (V n)) :
    r.area E ≤ r.width W * r.width V := by
  apply le_of_tendsto_of_tendsto (r.area_lim E) ((r.width_lim W).mul (r.width_lim V))
  filter_upwards [r.large] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  simp only [quad,lin,dimM,dimP]
  field_simp
  exact_mod_cast rectangle_cap (s1 n) (s2 n)

namespace Series
variable {k : ℝ} (s : Series k)

abbrev kernelClean (n : ℕ) := Stable.clean (transSpace (s.z n).Y)
abbrev kernelG (n : ℕ) := (s.kernelClean n).G
abbrev kernelW (n : ℕ) := (s.kernelClean n).W
abbrev kernelV (n : ℕ) := (s.kernelClean n).V

theorem kernel_area : s.path.area s.kernelG = s.y := by
  have h := s.path.clean_dim _ s.kernelClean
  exact h.symm.trans (s.path.transpose_lim (fun n => (s.z n).Y)).limUnder_eq

theorem kernel_width : s.path.width s.kernelW + s.path.width s.kernelV ≤ s.γ := by
  have he := (Stable.stability _ s.kernelClean).2.2.2.mono_left s.path.far
  have lim : Tendsto (fun n => meanRank (s.kernelG n)/n) s.path.F
      (𝓝 (s.path.width s.kernelW + s.path.width s.kernelV)) := by
    have h := ((s.path.width_lim s.kernelW).add (s.path.width_lim s.kernelV)).sub he
    rw [sub_zero] at h
    apply h.congr'
    exact Eventually.of_forall fun n => by
      simp only [lin,dimP,add_div,sub_div,kernelW,kernelV,kernelG,sub_sub_cancel]
  apply le_of_tendsto_of_tendsto' lim s.gamma_lim
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold meanRank
  refine (Finset.expect_le_expect (g:=fun _ => (s.topSeq n:ℝ)) ?_).trans_eq
    (Fintype.expect_const _)
  intro B _
  have sub := trans_mem.mp ((s.kernelClean n).sub B.property)
  have e := (top_rank_exists (s.z n).Y).choose_spec ⟨B.valᵀ,sub⟩
  change B.valᵀ.rank ≤ s.topSeq n at e
  rw [rank_transpose] at e
  exact_mod_cast e

theorem kernel_weight : s.y ≤ s.γ*max (s.g+s.y) (k+s.t-s.y) := by
  let i := s.path.width s.kernelW
  let j := s.path.width s.kernelV
  let G := Route.inner s.kernelG s.kernelV
  have sub (n) : G n ≤ columns (perp (s.z n).U) := by
    exact inf_le_of_left_le ((s.kernelClean n).sub.trans ((s.z n).f.Y_cols (s.z n).sub))
  have box : s.path.area G ≤ (s.g+s.y)*j := by
    rw [show s.g+s.y = 1-s.a by unfold g; ring]
    have h := s.path.rect (E:=G) (W:=fun n => perp (s.z n).U) (V:=s.kernelV)
      sub (fun _ => inf_le_right)
    exact h.trans_eq (congrArg (· * j) (s.path.perp_lim (fun n => (s.z n).U)).limUnder_eq)
  have spl := (s.path.split (ι:=fun n => (s.z n).σ) (E:=s.kernelG) (W:=s.kernelW) (V:=s.kernelV)
    (fun n => (s.throughY n).onSub (s.kernelClean n).sub)
    (fun n => (s.kernelClean n).strips) s.Y_cost).1
  rw [s.kernel_area] at spl
  have bound : s.y ≤ (k+s.t-s.y)*i+(s.g+s.y)*j :=
    by change s.y-(k+s.t-s.y)*i ≤ s.path.area G at spl; linarith
  let M := max (s.g+s.y) (k+s.t-s.y)
  have hi : 0 ≤ i := s.path.width_nonneg _
  have hj : 0 ≤ j := s.path.width_nonneg _
  have hp : 0 ≤ M := le_max_of_le_left (add_nonneg s.g_nonneg (s.path.area_nonneg _))
  calc
    _ ≤ M*i + M*j := bound.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hi)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hj))
    _ = (i+j)*M := by ring
    _ ≤ s.γ*M := mul_le_mul_of_nonneg_right s.kernel_width hp

theorem kernels : Kernels k s.t s.side s.flip.side :=
  ⟨⟨s.path.cols_nn _,s.path.cols_le _,s.gamma_nn⟩,fun _ => s.kernel_support,
    s.kernel_cross,s.kernel_weight⟩

end Series
end
end BinaryMM
