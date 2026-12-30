import BinaryMM.Regular

/-! The simultaneous little-o conclusions of Lemma 6. -/
namespace BinaryMM.Stable
open Module Matrix Finset Compression Filter Topology
open scoped Classical BigOperators
noncomputable section

private theorem vanishes {f : ℕ → ℝ} (h : ∀ n : ℕ, 1 ≤ n → 1 ≤ penalty n →
    0 ≤ f n ∧ penalty n*f n ≤ 8) : Tendsto f atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x:=(8:ℝ))).div_atTop penalty_top)
  · filter_upwards [eventually_ge_atTop 1,penalty_top.eventually (eventually_ge_atTop 1)]
      with n hn hp using (h n hn hp).1
  filter_upwards [eventually_ge_atTop 1,penalty_top.eventually (eventually_ge_atTop 1)]
    with n hn hp
  exact (le_div_iff₀ (by linarith : 0 < penalty n)).mpr (by rw [mul_comm]; exact (h n hn hp).2)

private theorem vanishes_width {x : ℕ → ℝ} (h : ∀ n : ℕ, 1 ≤ n → 1 ≤ penalty n →
    0 ≤ x n ∧ penalty n*x n ≤ 8*n) :
    Tendsto (fun n => x n/n) atTop (𝓝 0) := by
  apply vanishes
  intro n hn hp
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  refine ⟨div_nonneg (h n hn hp).1 pos.le,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ pos]
  exact (h n hn hp).2

/-- All estimates use the same subspace at each size. In this statement
    the rank of the concatenation is the dimension of the sum of images. -/
theorem stability (T : ∀ n, Space n) (a : ∀ n, Regular (T n)) :
    Tendsto (fun n => ((finrank F₂ (T n):ℝ) - finrank F₂ (a n).G)/(n:ℝ)^2) atTop (𝓝 0) ∧
    Tendsto (fun n => ((finrank F₂ (colSpan (a n).G):ℝ) - sampleWidth (size n) (a n).G)/n)
      atTop (𝓝 0) ∧
    Tendsto (fun n => ((finrank F₂ (rowSpan (a n).G):ℝ) - sampleRows (size n) (a n).G)/n)
      atTop (𝓝 0) ∧
    Tendsto (fun n => ((finrank F₂ (a n).W:ℝ) + finrank F₂ (a n).V - meanRank (a n).G)/n)
      atTop (𝓝 0) := by
  refine ⟨?_,vanishes_width (fun n => (a n).column_gap),
    vanishes_width (fun n => (a n).rows_gap),vanishes_width (fun n => (a n).weight_gap)⟩
  apply vanishes
  intro n hn _
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have le : (finrank F₂ (a n).G:ℝ) ≤ finrank F₂ (T n) :=
    Nat.cast_le.mpr (Submodule.finrank_mono (a n).sub)
  refine ⟨div_nonneg (sub_nonneg.mpr le) (sq_nonneg _),?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos pos)]
  exact (a n).cost.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

end
end BinaryMM.Stable
