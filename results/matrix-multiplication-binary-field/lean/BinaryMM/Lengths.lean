import BinaryMM.ExactRanks

/-! Lengths and both support inequalities for the shortened formula. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

theorem Route.subtract_width (r : Route) {l v : ℕ → ℕ} {m : ℝ} (P : ∀ n, Plane n)
    (hl : Tendsto (quad l) r.F (𝓝 m))
    (h : ∀ n, v n + n * dimP P n = l n) :
    Tendsto (quad v) r.F (𝓝 (m - r.width P)) := by
  refine (hl.sub (r.width_lim P)).congr' ?_
  filter_upwards [r.large] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  simp only [quad,lin,← h n,Nat.cast_add,Nat.cast_mul]
  field_simp
  ring

namespace Series
variable {k : ℝ} (s : Series k)

def g := 1-s.a-s.y
def hp := s.path.area (fun n => (s.z n).Hp)
def m := k-s.g+s.p+s.hp
def r := s.m-s.p-s.t
def b := s.m-s.a-s.t

theorem g_lim :
    Tendsto (quad fun n => Fintype.card (s.z n).rem.removed) s.path.F (𝓝 s.g) := by
  refine (((tendsto_const_nhds (x:=(1:ℝ))).sub (s.path.width_lim (fun n => (s.z n).U))).sub
    (s.path.area_lim (fun n => (s.z n).Y))).congr' ?_
  filter_upwards [s.path.large] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have he : (Fintype.card (s.z n).rem.removed:ℝ) + finrank F₂ (s.z n).Y +
      n*(finrank F₂ (s.z n).U:ℝ) = (n:ℝ)^2 := by exact_mod_cast (s.z n).removed_count
  simp only [quad,lin,dimM,dimP]
  field_simp
  linarith only [he]

theorem g_nonneg : 0 ≤ s.g := ge_of_tendsto' s.g_lim fun _ => by unfold quad; positivity

theorem hp_le : s.hp ≤ 1 - s.p := by
  rw [le_sub_iff_add_le]
  apply le_of_tendsto ((s.path.area_lim (fun n => (s.z n).Hp)).add
    (s.path.width_lim (fun n => (s.z n).P)))
  filter_upwards [s.path.large] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have he : (finrank F₂ (s.z n).Hp:ℝ) + n*(finrank F₂ (s.z n).P:ℝ) ≤
      (n:ℝ)^2 := by exact_mod_cast (s.z n).Hp_bound
  simp only [quad,lin,dimM,dimP]
  field_simp
  linarith only [he]

theorem m_lim : Tendsto (quad fun n => Fintype.card (s.z n).J) s.path.F (𝓝 s.m) := by
  have h := ((((s.inactive.sub (tendsto_const_nhds (x:=(1:ℝ)))).sub s.g_lim).add
    (s.path.width_lim (fun n => (s.z n).P))).add (s.path.area_lim (fun n => (s.z n).Hp)))
  rw [show 1+k-1 = k by ring] at h
  refine h.congr' ?_
  filter_upwards [s.path.large] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have he : (Fintype.card (s.z n).J:ℝ) + Fintype.card (s.z n).rem.removed + (n:ℝ)^2 =
      (Fintype.card (s.z n).ι:ℝ) + n*(finrank F₂ (s.z n).P:ℝ) + finrank F₂ (s.z n).Hp :=
    by exact_mod_cast (s.z n).length
  simp only [quad,lin,dimM,dimP]
  field_simp
  linarith only [he]

theorem left_cost : Tendsto (quad fun n => budget (s.z n).leftShort) s.path.F (𝓝 (s.m-s.p)) :=
  s.path.subtract_width (fun n => (s.z n).P) s.m_lim (fun n => (s.z n).left_count)

theorem right_cost : Tendsto (quad fun n => budget (s.z n).rightShort) s.path.F (𝓝 (s.m-s.a)) :=
  s.path.subtract_width (fun n => (s.z n).U) s.m_lim (fun n => (s.z n).right_count)

theorem pr : s.t ≤ s.p*s.r := by
  have h : (1+s.p)*s.t ≤ s.p*(s.m-s.p) :=
    Koszul.single (N:=id) (G:=fun n => (s.z n).T) (W:=fun n => (s.z n).P)
      (ι:=fun n => (s.z n).J) (fun n => (s.z n).leftShort) (fun _ _ h => col_mem h)
      (tendsto_id.mono_left s.path.far) (s.path.area_lim _) s.left_cost (s.path.width_lim _)
  unfold r
  linarith

theorem ab : s.t ≤ s.a*s.b := by
  have h : (1+s.a)*s.t ≤ s.a*(s.m-s.a) :=
    Koszul.single (N:=id) (G:=fun n => transSpace (s.z n).T) (W:=fun n => (s.z n).U)
      (ι:=fun n => (s.z n).J) (fun n => (s.z n).rightShort)
      (fun n B h => by
        have e := row_mem (trans_mem.mp h)
        change Bᵀᵀ ∈ columns (s.z n).U at e
        rwa [transpose_transpose] at e)
      (tendsto_id.mono_left s.path.far) (s.path.transpose_lim (fun n => (s.z n).T))
      s.right_cost (s.path.width_lim _)
  unfold b
  linarith

theorem small_t (hk : k ≤ 0.556) : s.t < 0.44 := by
  have hp : 0 ≤ s.p := s.path.width_nonneg _
  by_contra! h
  nlinarith [s.support,mul_le_mul_of_nonneg_left (add_le_add hk s.H_upper) hp,
    sq_nonneg (s.p - 0.558)]

theorem positive_t (hk : k ≤ 0.556) : 0 < s.t := by
  linarith only [s.flip.small_t hk,s.slice_bound,hk]

theorem positive_r (hk : k ≤ 0.556) : 0 < s.r :=
  pos_of_mul_pos_right ((s.positive_t hk).trans_le s.pr) (s.path.width_nonneg _)

theorem positive_b (hk : k ≤ 0.556) : 0 < s.b :=
  pos_of_mul_pos_right ((s.positive_t hk).trans_le s.ab) (s.path.width_nonneg _)

end Series
end
end BinaryMM
