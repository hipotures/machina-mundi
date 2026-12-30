import BinaryMM.Estimates
import BinaryMM.Sequence

/-! Limit passage for the exterior estimates. Fix k and round the
    limiting width up to l/k. First let n grow, then let k grow.
    This also works for width zero. -/
namespace BinaryMM.Koszul
open Filter Topology Module Compression
noncomputable section

variable {L : Filter ℕ} {N D E A U : ℕ → ℕ} {d e a x : ℝ}

private theorem tiled (hn : Tendsto N L atTop) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun i => ((N i/k:ℕ):ℝ) / N i) L (𝓝 (1/(k:ℝ))) := by
  have pos : 0 < (k:ℝ) := by exact_mod_cast hk
  have top : Tendsto (fun i => (N i:ℝ)) L atTop := tendsto_natCast_atTop_atTop.comp hn
  have bot := (tendsto_const_nhds (x:=1/(k:ℝ))).sub
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop top)
  rw [sub_zero] at bot
  apply bot.squeeze' tendsto_const_nhds
  · filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
    have pos' : 0 < (N i:ℝ) := by exact_mod_cast (show 0 < N i from hi)
    have h : (N i:ℝ) < ((N i/k:ℕ):ℝ)*k+k := by
      exact_mod_cast (Nat.lt_div_mul_add (a:=N i) hk)
    field_simp
    linarith
  · filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
    have pos' : 0 < (N i:ℝ) := by exact_mod_cast (show 0 < N i from hi)
    rw [div_le_div_iff₀ pos' pos,one_mul]
    exact_mod_cast Nat.div_mul_le_self (N i) k

private theorem width_error (hn : Tendsto N L atTop)
    (hu : Tendsto (fun i => (U i:ℝ)/N i) L (𝓝 x)) {k l : ℕ} (hk : 0 < k)
    (hl : k*x ≤ l) :
    Tendsto (fun i => ((U i-N i/k*l:ℕ):ℝ)/N i) L (𝓝 0) := by
  have h := (hu.sub ((tiled hn hk).mul_const (l:ℝ))).max (tendsto_const_nhds (x:=0))
  have pos : 0 < (k:ℝ) := by exact_mod_cast hk
  have le : x ≤ 1/(k:ℝ)*l := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ pos,mul_comm]; exact hl
  rw [max_eq_right (sub_nonpos.mpr le)] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [div_mul_eq_mul_div,← sub_div]
  rcases le_total (N i/k*l) (U i) with hle|hle
  · rw [Nat.cast_sub hle,Nat.cast_mul,max_eq_left]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hle)) (Nat.cast_nonneg _)
  · rw [Nat.sub_eq_zero_of_le hle,Nat.cast_zero,zero_div,max_eq_right]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hle)) (Nat.cast_nonneg _)

variable [L.NeBot]

theorem fixed_blocks (hn : Tendsto N L atTop)
    (hd : Tendsto (fun i => (D i:ℝ)/(N i:ℝ)^2) L (𝓝 d))
    (he : Tendsto (fun i => (E i:ℝ)/(N i:ℝ)^2) L (𝓝 e))
    (ha : Tendsto (fun i => (A i:ℝ)/(N i:ℝ)^2) L (𝓝 a))
    (hu : Tendsto (fun i => (U i:ℝ)/N i) L (𝓝 x))
    (h : ∀ i, Bounds (N i) (D i) (E i) (A i) (U i))
    (p l : ℕ) (hl : 1 ≤ l) (hk : l ≤ p+1) (hx : ((p+1:ℕ):ℝ)*x ≤ l) :
    p*d + l*e ≤ l*a := by
  have top : Tendsto (fun i => (N i:ℝ)) L atTop := tendsto_natCast_atTop_atTop.comp hn
  let c := 2*(p+l).choose p+1
  have L := (hd.const_mul (p:ℝ)).add (he.const_mul (l:ℝ))
  have R := ((ha.add ((tendsto_const_nhds (x:=(c:ℝ))).div_atTop top)).const_mul (l:ℝ)).add
    ((width_error hn hu (Nat.succ_pos p) hx).const_mul (2:ℝ) |>.const_mul ((p+l:ℕ):ℝ))
  rw [add_zero,mul_zero,mul_zero,add_zero] at R
  apply le_of_tendsto_of_tendsto L R
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
  have pos : 0 < (N i:ℝ) := by exact_mod_cast (show 0 < N i from hi)
  have f : (p:ℝ)*D i + (l:ℝ)*E i ≤ (l:ℝ)*(A i+(c:ℝ)*N i) +
      ((p+l:ℕ):ℝ)*(2*((N i:ℝ)*((U i-N i/(p+1)*l:ℕ):ℝ))) := by
    exact_mod_cast (h i).2 p l hl hk
  field_simp
  linarith only [f]

theorem Bounds.limit (hn : Tendsto N L atTop)
    (hd : Tendsto (fun i => (D i:ℝ)/(N i:ℝ)^2) L (𝓝 d))
    (he : Tendsto (fun i => (E i:ℝ)/(N i:ℝ)^2) L (𝓝 e))
    (ha : Tendsto (fun i => (A i:ℝ)/(N i:ℝ)^2) L (𝓝 a))
    (hu : Tendsto (fun i => (U i:ℝ)/N i) L (𝓝 x))
    (h : ∀ i, Bounds (N i) (D i) (E i) (A i) (U i)) :
    d ≤ (a-e)*x := by
  have xpos : 0 ≤ x := ge_of_tendsto' hu (fun _ => by positivity)
  have xle : x ≤ 1 := by
    refine le_of_tendsto hu ?_
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
    have pos : 0 < (N i:ℝ) := by exact_mod_cast (show 0 < N i from hi)
    exact (div_le_one pos).mpr (by exact_mod_cast (h i).1)
  by_contra! hbad
  have gap := sub_pos.mpr hbad
  obtain ⟨p,hp⟩ := exists_nat_gt (2*|a-e| / (d-(a-e)*x))
  rw [div_lt_iff₀ gap] at hp
  let l := min (p+1) (⌊((p+1:ℕ):ℝ)*x⌋₊+1)
  have hl : 1 ≤ l := by unfold l; omega
  have hk : l ≤ p+1 := min_le_left _ _
  have hx : ((p+1:ℕ):ℝ)*x ≤ l := by
    unfold l
    rw [Nat.cast_min]
    push_cast
    exact le_min (mul_le_of_le_one_right (by positivity) xle) (Nat.lt_floor_add_one _).le
  have upper : (l:ℝ) ≤ ((p+1:ℕ):ℝ)*x+1 := by
    have ll : l ≤ ⌊((p+1:ℕ):ℝ)*x⌋₊+1 := min_le_right _ _
    have c := Nat.cast_le (α:=ℝ) |>.mpr ll
    rw [Nat.cast_add,Nat.cast_one] at c
    exact c.trans (add_le_add_left (Nat.floor_le (by positivity)) 1)
  have val := fixed_blocks hn hd he ha hu h p l hl hk hx
  push_cast at hx upper
  have err : ((l:ℝ)-p*x)*(a-e) ≤ 2*|a-e| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  linarith only [err,hp,val]

variable {ι : ℕ → Type} [∀ i, Fintype (ι i)]
    {G : ∀ i, Space (N i)} {W V : ∀ i, Plane (N i)} {b : ℝ}

/-- Lemma 5, equation (3.1), with the second inequality cleared of denominators.
    The input lists may contain terms that vanish on G. -/
theorem both (g : ∀ i, Restricted (G i) (ι i)) (F : ∀ i, Mat F₂ (N i))
    (hw : ∀ i, pushed (G i) (F i) ≤ columns (W i))
    (hv : ∀ i, killed (G i) (F i) ≤ columns (V i))
    (hn : Tendsto N L atTop)
    (hd : Tendsto (fun i => (finrank F₂ (pushed (G i) (F i)):ℝ)/(N i:ℝ)^2) L (𝓝 d))
    (he : Tendsto (fun i => (finrank F₂ (G i):ℝ)/(N i:ℝ)^2) L (𝓝 e))
    (ha : Tendsto (fun i => (budget (g i):ℝ)/(N i:ℝ)^2) L (𝓝 a))
    (hx : Tendsto (fun i => (finrank F₂ (W i):ℝ)/N i) L (𝓝 x))
    (hb : Tendsto (fun i => (finrank F₂ (V i):ℝ)/N i) L (𝓝 b)) :
    d ≤ (a-e)*x ∧ (1+max x b)*e ≤ max x b*a := by
  have hm : Tendsto (fun i => ((max (finrank F₂ (W i)) (finrank F₂ (V i)):ℕ):ℝ)/N i)
      L (𝓝 (max x b)) := by
    refine (hx.max hb).congr' (Eventually.of_forall fun i => ?_)
    dsimp only
    rw [Nat.cast_max]
    rcases le_total (finrank F₂ (W i)) (finrank F₂ (V i)) with h|h
    · have h' : (finrank F₂ (W i):ℝ) ≤ finrank F₂ (V i) := by exact_mod_cast h
      rw [max_eq_right h',max_eq_right (div_le_div_of_nonneg_right h' (Nat.cast_nonneg _))]
    · have h' : (finrank F₂ (V i):ℝ) ≤ finrank F₂ (W i) := by exact_mod_cast h
      rw [max_eq_left h',max_eq_left (div_le_div_of_nonneg_right h' (Nat.cast_nonneg _))]
  refine ⟨Bounds.limit hn hd he ha hx (fun i => projection_bounds (g i) (F i) (W i) (hw i)),?_⟩
  have est := Bounds.limit hn he he ha hm (fun i =>
    joint_bounds (g i) (F i) (W i) (V i) (hw i) (hv i))
  linarith only [est]

theorem single (g : ∀ i, Restricted (G i) (ι i))
    (hw : ∀ i, G i ≤ columns (W i)) (hn : Tendsto N L atTop)
    (he : Tendsto (fun i => (finrank F₂ (G i):ℝ)/(N i:ℝ)^2) L (𝓝 e))
    (ha : Tendsto (fun i => (budget (g i):ℝ)/(N i:ℝ)^2) L (𝓝 a))
    (hx : Tendsto (fun i => (finrank F₂ (W i):ℝ)/N i) L (𝓝 x)) :
    (1+x)*e ≤ x*a := by
  have eq (i : ℕ) : pushed (G i) 1 = G i := by
    have one : LinearMap.mulRight F₂ (1 : Mat F₂ (N i)) = LinearMap.id :=
      LinearMap.ext fun _ => mul_one _
    rw [pushed,one,Submodule.map_id]
  have est := Bounds.limit hn he he ha hx (fun i => by
    have z := projection_bounds (g i) 1 (W i) (by rw [eq]; exact hw i)
    rwa [eq] at z)
  linarith only [est]

end
end BinaryMM.Koszul
