import BinaryMM.TupleMass

/-! Minimize the actual support and strip dimensions, with a penalty
    for lost dimension. The same minimizer controls all sample sizes. -/
namespace BinaryMM.Stable
open Module Matrix Finset Compression
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {G E : Space n} {W V : Plane n} {c : ℝ}

def score (c : ℝ) (G : Space n) (W V : Plane n) : ℝ :=
  n*((finrank F₂ (colSpan G):ℝ) + finrank F₂ (rowSpan G) + finrank F₂ W + finrank F₂ V)
    - c*finrank F₂ G

def Optimal (c : ℝ) (G : Space n) (W V : Plane n) : Prop :=
  ∀ (E : Space n) (A B : Plane n), E ≤ G → E ≤ columns A ⊔ rows B →
    score c G W V ≤ score c E A B

theorem choose_space (T : Space n) (c : ℝ) :
    ∃ (G : Space n) (W V : Plane n), G ≤ T ∧ W ≤ colSpan G ∧ V ≤ rowSpan G ∧
      G ≤ columns W ⊔ rows V ∧
      c*((finrank F₂ T:ℝ) - finrank F₂ G) ≤ 4*(n:ℝ)^2 ∧ Optimal c G W V := by
  let S := univ.filter (fun z : Space n × Plane n × Plane n =>
    z.1 ≤ T ∧ z.1 ≤ columns z.2.1 ⊔ rows z.2.2)
  have init : (T,colSpan T,rowSpan T) ∈ S := mem_filter.mpr ⟨mem_univ _,le_rfl,
    le_sup_of_le_left (fun _ h => col_mem h)⟩
  obtain ⟨⟨G,W,V⟩,ok,best⟩ := exists_min_image S
    (fun z => score c z.1 z.2.1 z.2.2) ⟨_,init⟩
  obtain ⟨_,hG,inc⟩ := mem_filter.mp ok
  change G ≤ T at hG
  change G ≤ columns W ⊔ rows V at inc
  have best' (E : Space n) (X Y : Plane n) (he : E ≤ T) (hi : E ≤ columns X ⊔ rows Y) :
      score c G W V ≤ score c E X Y :=
    best (E,X,Y) (mem_filter.mpr ⟨mem_univ _,he,hi⟩)
  clear init best ok S
  let A := W ⊓ colSpan G
  let B := V ⊓ rowSpan G
  have sm : score c G A B ≤ score c G W V := by
    have e : (finrank F₂ A:ℝ) ≤ finrank F₂ W := Nat.cast_le.mpr (Submodule.finrank_mono inf_le_left)
    have f : (finrank F₂ B:ℝ) ≤ finrank F₂ V := Nat.cast_le.mpr (Submodule.finrank_mono inf_le_left)
    unfold score
    refine sub_le_sub ?_ le_rfl
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith only [e,f]
  refine ⟨G,A,B,hG,inf_le_right,inf_le_right,shrink_strips inc,?_,?_⟩
  · have ref : score c G A B ≤ score c T (colSpan T) (rowSpan T) := sm.trans
      (best' T _ _ le_rfl (le_sup_of_le_left (fun _ h => col_mem h)))
    have p : (finrank F₂ (colSpan T):ℝ) ≤ n := Nat.cast_le.mpr (dim_plane _)
    have q : (finrank F₂ (rowSpan T):ℝ) ≤ n := Nat.cast_le.mpr (dim_plane _)
    have nn : 0 ≤ (n:ℝ)*((finrank F₂ (colSpan G):ℝ) + finrank F₂ (rowSpan G) +
        finrank F₂ A + finrank F₂ B) := by positivity
    unfold score at ref
    linarith only [ref,nn,mul_le_mul_of_nonneg_left p (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left q (Nat.cast_nonneg n)]
  · intro E X Y le incl
    exact sm.trans (best' E X Y (le.trans hG) incl)

theorem cols_le (h : E ≤ columns W) : colSpan E ≤ W :=
  iSup_le fun A => by rintro _ ⟨x,rfl⟩; exact h A.property x

theorem rows_le (h : E ≤ rows V) : rowSpan E ≤ V :=
  iSup_le fun A => by rintro _ ⟨x,rfl⟩; exact h A.property x

theorem narrow (hc : 0 ≤ c) (opt : Optimal c G W V) (hn : 1 ≤ n) :
    (finrank F₂ W:ℝ) + finrank F₂ V ≤ meanRank G + 4*(1+c)*(n:ℝ)^(2/3:ℝ) := by
  obtain ⟨E,A,B,le,_,_,inc,sz,width⟩ := compression G hn
  have e := opt E A B le inc
  have p := cols_le (show E ≤ columns (colSpan G) from fun _ h => col_mem (le h))
  have q := rows_le (show E ≤ rows (rowSpan G) from fun _ h => row_mem (le h))
  have pt : (finrank F₂ (colSpan E):ℝ) ≤ finrank F₂ (colSpan G) :=
    Nat.cast_le.mpr (Submodule.finrank_mono p)
  have qt : (finrank F₂ (rowSpan E):ℝ) ≤ finrank F₂ (rowSpan G) :=
    Nat.cast_le.mpr (Submodule.finrank_mono q)
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  rw [show (5/3:ℝ) = 2/3+1 by norm_num,Real.rpow_add_one pos.ne'] at sz
  unfold score at e
  apply le_of_mul_le_mul_left _ pos
  linarith only [e,mul_le_mul_of_nonneg_left sz hc,mul_le_mul_of_nonneg_left width pos.le,
    mul_le_mul_of_nonneg_left pt pos.le,mul_le_mul_of_nonneg_left qt pos.le]

end
end BinaryMM.Stable
