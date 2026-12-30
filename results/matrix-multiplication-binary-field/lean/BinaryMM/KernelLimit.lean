import BinaryMM.KernelRank

/-! The limiting support and cross constraints in Lemma 8. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

variable {n : ℕ}

theorem top_rank_exists (E : Space n) : ∃ A : E, ∀ B : E, B.val.rank ≤ A.val.rank := by
  obtain ⟨A,_,ha⟩ := Finset.exists_max_image Finset.univ (fun B : E => B.val.rank)
    Finset.univ_nonempty
  exact ⟨A,fun B => ha B (Finset.mem_univ _)⟩

def top_rank (E : Space n) := (top_rank_exists E).choose

theorem Route.cost_exists (r : Route) {u v : ℕ → ℕ} {a : ℝ} (h : ∀ n, u n ≤ v n)
    (lim : Tendsto (quad v) r.F (𝓝 a)) : ∃ l : ℝ, Tendsto (quad u) r.F (𝓝 l) := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds (Ultrafilter.map (quad u) r.U)
    (s := Set.Icc (0:ℝ) (a+1)) (by
      rw [Ultrafilter.coe_map,le_principal_iff]
      apply mem_map.mpr
      filter_upwards [lim.eventually (gt_mem_nhds (by linarith : a < a+1))] with n hn
      refine ⟨by unfold quad; positivity,?_⟩
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (h n)) (sq_nonneg _)).trans hn.le)
  exact ⟨x,hx⟩

namespace Parts
variable {ι σ : Type} [Fintype ι] [Fintype σ] (f : Parts n ι σ)

theorem swapS : f.S.swap.Valid f.Y := by
  intro A X B hx
  have he : f.swap.I.eval A X B = 0 := Finset.sum_eq_zero fun j _ =>
    by rw [show f.swap.I.b j X = 0 from mem_nulls.mp hx j,mul_zero,zero_mul]
  rw [f.swap.trilinear,he,zero_add]
  rfl

theorem final_le : budget f.finalY ≤ Fintype.card σ := by
  have hk := f.baseK.total
  have hl := f.partition
  change Fintype.card f.baseK.kept - _ ≤ _
  omega

end Parts
namespace Series
variable {k : ℝ} (s : Series k)

def c := s.path.cols (fun n => (s.z n).Y)
def topSeq (n : ℕ) := (top_rank (s.z n).Y).val.rank
def γ := limUnder s.path.F (lin s.topSeq)
def side : Check.Side := ⟨s.a,s.g,s.y,s.c,s.γ⟩

theorem gamma_lim : Tendsto (lin s.topSeq) s.path.F (𝓝 s.γ) := by
  refine s.path.common fun n => ⟨by unfold lin; positivity,?_⟩
  have h : s.topSeq n ≤ n := by simpa [topSeq] using rank_le_card_width (top_rank (s.z n).Y).val
  by_cases hn : n=0
  · simp [hn,lin]
  rw [lin,div_le_one (by positivity)]
  exact_mod_cast h

theorem gamma_nn : 0 ≤ s.γ := ge_of_tendsto' s.gamma_lim fun _ => by unfold lin; positivity

theorem kernel_support : s.c^2+s.y ≤ (k+s.t+s.g)*s.c := by
  let G := fun n => (s.z n).Y
  have he : (1+s.c)*s.y ≤ s.c*(1+k+s.t+s.path.rowsOf G-1-s.c) :=
    s.path.out_bound (E:=G) (ι:=fun n => (s.z n).σ) (fun n => (s.z n).f.S.swap)
      (fun n => (s.z n).f.swapS) s.active s.raw_lim
  have sub (n) : G n ≤ rows (perp (s.z n).U) := by
    intro A ha
    change Aᵀ ∈ columns (perp (s.z n).U)
    apply (s.z n).f.Y_cols (s.z n).sub
    rw [trans_mem,transpose_transpose]
    exact ha
  have h : s.path.rowsOf G ≤ 1 - s.a := by
    have e := s.path.rows_sub sub
    exact e.trans_eq (s.path.perp_lim (fun n => (s.z n).U)).limUnder_eq
  have hc : 0 ≤ s.c := s.path.cols_nn _
  unfold g
  linarith only [he,mul_le_mul_of_nonneg_left h hc]

theorem cross_cost : ∃ l : ℝ,
    Tendsto (quad fun n => budget (s.z n).f.finalY) s.path.F (𝓝 l) ∧
    l + (1-s.c)*s.flip.γ ≤ k+s.t := by
  obtain ⟨l,hl⟩ := s.path.cost_exists (fun n => (s.z n).f.final_le) s.active
  refine ⟨l,hl,?_⟩
  have h : l + (1-s.c)*s.flip.γ + 1 ≤ 1+k+s.t+0 := by
    apply le_of_tendsto_of_tendsto
      ((hl.add ((s.path.perp_lim (fun n => colSpan (s.z n).Y)).mul s.flip.gamma_lim)).add
        tendsto_const_nhds)
      ((s.active.add s.raw_lim).add s.small)
    filter_upwards [s.path.large] with n hn
    have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
    simp only [quad,lin,dimM,dimP]
    field_simp
    have he := (s.z n).f.kernel_budget (top_rank (s.flip.z n).Y).property
    exact_mod_cast he
  linarith

theorem kernel_cross (hy : 0 < s.y) :
    (1-s.c)*s.flip.γ ≤ k+s.t-s.y-s.y/(s.g+s.y) := by
  obtain ⟨l,hl,bound⟩ := s.cross_cost
  have h : (1+(1-s.a))*s.y ≤ (1-s.a)*l :=
    Koszul.single (N:=id) (G:=fun n => transSpace (s.z n).Y)
      (W:=fun n => perp (s.z n).U) (ι:=fun n => (s.z n).f.baseK.kept)
      (fun n => (s.z n).f.finalY) (fun n => (s.z n).f.Y_cols (s.z n).sub)
      (tendsto_id.mono_left s.path.far) (s.path.transpose_lim (fun n => (s.z n).Y)) hl
      (s.path.perp_lim _)
  have w : 0 < s.g+s.y := add_pos_of_nonneg_of_pos s.g_nonneg hy
  have hl' : s.y/(s.g+s.y) ≤ l-s.y := by
    rw [div_le_iff₀ w,show s.g+s.y = 1-s.a by unfold g; ring]
    linarith only [h]
  linarith only [hl',bound]

end Series
end
end BinaryMM
