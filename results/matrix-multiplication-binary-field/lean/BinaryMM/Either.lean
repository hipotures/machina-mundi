import BinaryMM.StripSplit

/-! The disjunction in Lemma 7, with the column width of the
    kernel itself as a witness. No minimization over d is needed. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

def Alternative (t i j w ξ : ℝ) : Prop :=
  t ≤ i*ξ ∨ ∃ d : ℝ, 0 < d ∧ t ≤ i*d ∧ (d+t/d-j-w)*t ≤ (i*(t+i)-t)*ξ

theorem scalar_alternative {t i j x z d e v : ℝ} (ht : 0 < t) (hi : 0 < i)
    (hx : 0 ≤ x) (h1 : t-i*x ≤ e) (h2 : t ≤ i*max x d)
    (h3 : (1+d)*e ≤ d*(t+j+v-d)) (h4 : v ≤ z) :
    Alternative t i j (x+z) x := by
  by_cases h : t ≤ i*x
  · exact Or.inl h
  have htd : t ≤ i*d := by
    rcases le_total x d with le|le
    · rwa [max_eq_right le] at h2
    · rw [max_eq_left le] at h2; contradiction
  have hd : 0 < d := pos_of_mul_pos_right (ht.trans_le htd) hi.le
  refine Or.inr ⟨d,hd,htd,?_⟩
  have aux : d + (t-i*x)/d ≤ i*x+j+z := by
    rw [← le_sub_iff_add_le',div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1+d),h3,
      mul_le_mul_of_nonneg_left h4 hd.le]
  have mx := mul_le_mul_of_nonneg_right htd (mul_nonneg hi.le hx)
  have he : i*x/d*t ≤ i*i*x := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hd]
    linarith only [mx]
  rw [sub_div] at aux
  linarith only [he,mul_le_mul_of_nonneg_right aux ht.le]

namespace Route
variable (r : Route) {E : ∀ n, Space n} {W V : ∀ n, Plane n}
    {ι : ℕ → Type} [∀ n, Fintype (ι n)] {m i j t : ℝ}

theorem alternative (z : ∀ n, Terms n (ι n))
    (valid : ∀ n, (z n).Valid (E n))
    (strip : ∀ n, E n ≤ columns (W n) ⊔ rows (V n))
    (len : Tendsto (quad fun n => Fintype.card (ι n)) r.F (𝓝 m))
    (cost : Tendsto (quad fun n => budget ((z n).toRestricted _ (valid n))) r.F (𝓝 (t+i)))
    (out : Tendsto (quad (dimM fun n => nulls (z n).c)) r.F (𝓝 (1+t+j-m)))
    (area : r.area E = t) (ht : 0 < t) (hi : 0 < i) :
    Alternative t i j (r.width W+r.width V) (r.width W) := by
  let G := inner E V
  have split := r.split (fun n => (z n).toRestricted _ (valid n)) strip cost
  rw [area,add_sub_cancel_left] at split
  have proj := r.out_bound (E:=G) z (fun n A B X h => valid n A B X h.1) len out
  rw [show m+(1+t+j-m)+r.rowsOf G-1-r.cols G = t+j+r.rowsOf G-r.cols G by ring] at proj
  exact scalar_alternative ht hi (r.width_nonneg W) split.1 split.2 proj
    (r.rows_sub (fun _ => inf_le_right))

theorem nulls_lim (E : ∀ n, Space n) :
    Tendsto (quad (dimM fun n => killers (E n))) r.F (𝓝 (1-r.cols E)) := by
  refine (r.perp_lim (fun n => colSpan (E n))).congr' ?_
  filter_upwards [r.large] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  simp only [quad,lin,dimP,dimM]
  field_simp
  rw [mul_comm]
  exact_mod_cast (rows_dim (perp (colSpan (E n)))).symm

end Route

namespace Series
variable {k : ℝ} (s : Series k)

theorem left_out : Tendsto (quad (dimM fun n => nulls (s.z n).short.c))
    s.path.F (𝓝 (1+s.t+s.b-s.m)) := by
  rw [show 1+s.t+s.b-s.m = 1-s.a by unfold b; ring]
  have h := s.path.nulls_lim (fun n => transSpace (s.z n).T)
  have e : s.path.cols (fun n => transSpace (s.z n).T) = s.a := by
    unfold Route.cols; simp only [trans_col]; rfl
  rw [e] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  exact congrArg (fun E : Space n => (finrank F₂ E:ℝ)/(n:ℝ)^2) (s.z n).valid.last_nulls.symm

theorem right_out : Tendsto (quad (dimM fun n => nulls (s.z n).short.mirror.c))
    s.path.F (𝓝 (1+s.t+s.r-s.m)) := by
  rw [show 1+s.t+s.r-s.m = 1-s.p by unfold r; ring]
  refine (s.path.nulls_lim (fun n => (s.z n).T)).congr' (Eventually.of_forall fun n => ?_)
  change _ = (finrank F₂ (nulls ((s.z n).f.I.shorten (s.z n).T).a):ℝ)/(n:ℝ)^2
  rw [(s.z n).valid.first_nulls]
  rfl

theorem left_either (hk : k ≤ 0.556) : Alternative s.t s.r s.b (s.x+s.zeta) s.x := by
  have c := s.left_cost
  rw [show s.m-s.p = s.t+s.r by unfold r; ring] at c
  exact s.path.alternative (ι:=fun n => (s.z n).J) (E:=fun n => (s.z n).T)
    (W:=fun n => (s.z n).W) (V:=fun n => (s.z n).V)
    (fun n => (s.z n).short) (fun n => (s.z n).valid.shorten)
    (fun n => (s.z n).clean.strips) s.m_lim c s.left_out rfl (s.positive_t hk) (s.positive_r hk)

theorem right_either (hk : k ≤ 0.556) : Alternative s.t s.b s.r (s.x+s.zeta) s.zeta := by
  have c := s.right_cost
  rw [show s.m-s.a = s.t+s.b by unfold b; ring] at c
  rw [add_comm]
  exact s.path.alternative (ι:=fun n => (s.z n).J) (E:=fun n => transSpace (s.z n).T)
    (W:=fun n => (s.z n).V) (V:=fun n => (s.z n).W)
    (fun n => (s.z n).short.mirror) (fun n => (s.z n).valid.shorten.mirror)
    (fun n => strip_transpose (s.z n).clean.strips) s.m_lim c s.right_out
    (s.path.transpose_lim (fun n => (s.z n).T)).limUnder_eq (s.positive_t hk) (s.positive_b hk)

end Series
end
end BinaryMM
