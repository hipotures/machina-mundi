import Mathlib.Topology.Sequences
import BinaryMM.Balance
import BinaryMM.Asymptotic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.FieldSimp

namespace BinaryMM
open Filter Topology
open scoped ENNReal

noncomputable def ratio (n : ℕ) := (rank F₂ n : ℝ)/(n:ℝ)^2

/-- A hypothetical counterexample yields a finite real limiting coefficient.
    The use of ENNReal in Target also covers superquadratic growth. -/
theorem realizing (h : ¬ Target F₂) :
    ∃ (R : ℝ) (N : ℕ → ℕ), R ≤ 389/125 ∧ Tendsto N atTop atTop ∧
      Tendsto (fun i => ratio (N i)) atTop (𝓝 R) := by
  have he : lowerLimit F₂ ≤ ENNReal.ofReal (389/125) := le_of_not_gt h
  have hf : lowerLimit F₂ ≠ ⊤ := (he.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨N,hN,t⟩ := exists_seq_tendsto_liminf
    (f:=atTop) (u:=fun n => ENNReal.ofReal (ratio n))
  refine ⟨(lowerLimit F₂).toReal,N,?_,t,?_⟩
  · simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 389/125)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  · have lim := (ENNReal.tendsto_toReal hf).comp hN
    refine lim.congr' (Eventually.of_forall fun i => ?_)
    exact ENNReal.toReal_ofReal (by unfold ratio; positivity)

noncomputable def chosen (n : ℕ) : Formula F₂ n (rank F₂ n) := Classical.choice (minimal _ _)

noncomputable def slice (n : ℕ) : Mat F₂ n :=
  Classical.choose ((chosen n).balanced rfl n.sqrt)

noncomputable def supportSize (n : ℕ) := Fintype.card ((chosen n).Active (slice n))

private theorem sqrt_top : Tendsto Nat.sqrt atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b*b)] with n h using Nat.le_sqrt.mpr h

theorem small_slice :
    Tendsto (fun n => ((slice n).rank:ℝ)/n) atTop (𝓝 0) := by
  have top : Tendsto (fun n : ℕ => (n.sqrt:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp sqrt_top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop top)
  · exact Eventually.of_forall fun n => by positivity
  filter_upwards [eventually_ge_atTop 1,sqrt_top.eventually (eventually_ge_atTop 1)] with n hn hs
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have q : 0 < (n.sqrt:ℝ) := by exact_mod_cast (show 0 < n.sqrt from hs)
  rw [div_le_div_iff₀ p q,one_mul]
  have low := (Classical.choose_spec ((chosen n).balanced rfl n.sqrt)).1
  change (slice n).rank ≤ n.sqrt at low
  exact_mod_cast (Nat.mul_le_mul_right _ low).trans (Nat.sqrt_le n)

private theorem discrepancy (n : ℕ) (hn : 1 ≤ n) :
    (ratio n-2*((supportSize n:ℝ)/(n:ℝ)^2))^2 ≤
      ratio n/n + (ratio n)^2*(1/2)^n.sqrt := by
  have h := (Classical.choose_spec ((chosen n).balanced rfl n.sqrt)).2
  change ((rank F₂ n:ℝ)-2*(supportSize n:ℝ))^2 ≤ _ at h
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  unfold ratio
  field_simp
  nlinarith only [h]

theorem balanced_limit {N : ℕ → ℕ} {R : ℝ} (t : Tendsto N atTop atTop)
    (lim : Tendsto (fun i => ratio (N i)) atTop (𝓝 R)) :
    Tendsto (fun i => (supportSize (N i):ℝ)/(N i:ℝ)^2) atTop (𝓝 (R/2)) := by
  have top : Tendsto (fun i => (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp t
  have pow := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp (sqrt_top.comp t)
  have small := ((lim.div_atTop top).add ((lim.pow 2).mul pow)).sqrt
  rw [mul_zero,add_zero,Real.sqrt_zero] at small
  have disc : Tendsto (fun i => ratio (N i)-2*((supportSize (N i):ℝ)/(N i:ℝ)^2))
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
    · exact Eventually.of_forall fun i => abs_nonneg _
    filter_upwards [t.eventually (eventually_ge_atTop 1)] with i hi
    have e := Real.sqrt_le_sqrt (discrepancy _ hi)
    rw [Real.sqrt_sq_eq_abs] at e
    exact e
  have ans := (lim.sub disc).div_const 2
  rw [sub_zero] at ans
  exact ans.congr' (Eventually.of_forall fun i => by dsimp; ring)

open LinearMap Module

noncomputable def T₀ (n : ℕ) := ker ((chosen n).readB (slice n))
noncomputable def D₀ (n : ℕ) := ker ((chosen n).emit (slice n)).dualMap

noncomputable def dims (n : ℕ) : ℝ × ℝ :=
  ((finrank F₂ (T₀ n) : ℝ)/(n:ℝ)^2,(finrank F₂ (D₀ n) : ℝ)/(n:ℝ)^2)

private theorem dims_mem (n : ℕ) :
    dims n ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 := by
  have t := (T₀ n).finrank_le
  have u := (D₀ n).finrank_le
  simp only [Subspace.dual_finrank_eq, finrank_matrix,Fintype.card_fin,finrank_self,
    mul_one] at t u
  have unit (a : ℕ) (e : a ≤ n*n) : (a:ℝ)/(n:ℝ)^2 ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by positivity,?_⟩
    by_cases h : n=0
    · simp [h]
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)^2),one_mul,sq]
    exact_mod_cast e
  exact ⟨unit _ t,unit _ u⟩

private theorem finite_slice (n : ℕ) (h : 1 ≤ n) :
    2 ≤ (supportSize n:ℝ)/(n:ℝ)^2+(dims n).1+(dims n).2+((slice n).rank:ℝ)/n := by
  have e := (chosen n).slice_bound (slice n)
  change 2*n^2 ≤ supportSize n + finrank F₂ (T₀ n) + finrank F₂ (D₀ n) + n*(slice n).rank at e
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from h)
  dsimp only [dims]
  field_simp
  exact_mod_cast e

/-- A common sequence of actual minimal formulas and low-rank slices.
    The two kernels have limiting dimensions t and u before orientation. -/
structure SliceLimit (N : ℕ → ℕ) (R t u : ℝ) : Prop where
  grows : Tendsto N atTop atTop
  coeff : Tendsto (fun i => ratio (N i)) atTop (𝓝 R)
  low : Tendsto (fun i => ((slice (N i)).rank:ℝ)/(N i:ℝ)) atTop (𝓝 0)
  active : Tendsto (fun i => (supportSize (N i):ℝ)/(N i:ℝ)^2) atTop (𝓝 (R/2))
  kerT : Tendsto (fun i => (dims (N i)).1) atTop (𝓝 t)
  kerD : Tendsto (fun i => (dims (N i)).2) atTop (𝓝 u)

theorem SliceLimit.sylvester {N R t u} (a : SliceLimit N R t u) :
    1 ≤ (R/2-1)+t+u := by
  have lim := ((a.active.add a.kerT).add a.kerD).add a.low
  have e : 2 ≤ R/2+t+u+0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    filter_upwards [a.grows.eventually (eventually_ge_atTop 1)] with i hi using finite_slice _ hi
  linarith

theorem limit_of_failure (h : ¬ Target F₂) :
    ∃ (N : ℕ → ℕ) (R t u : ℝ), R ≤ 389/125 ∧ SliceLimit N R t u ∧
      t ∈ Set.Icc (0:ℝ) 1 ∧ u ∈ Set.Icc (0:ℝ) 1 ∧ 1 ≤ (R/2-1)+t+u := by
  obtain ⟨R,N,hR,tN,lim⟩ := realizing h
  obtain ⟨⟨t,u⟩,mem,g,mono,conv⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x:=fun i => dims (N i)) (fun i => dims_mem _)
  have gr := mono.tendsto_atTop
  have tl := tN.comp gr
  have pair : SliceLimit (N ∘ g) R t u :=
    ⟨tl,lim.comp gr,small_slice.comp tl,(balanced_limit tN lim).comp gr,
      (continuous_fst.tendsto _).comp conv,(continuous_snd.tendsto _).comp conv⟩
  exact ⟨N ∘ g,R,t,u,hR,pair,mem.1,mem.2,pair.sylvester⟩

end BinaryMM
