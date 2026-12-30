import BinaryMM.Parts

/-! Column and row dimensions. The two annihilations in Section 4
    are exact even after replacing the raw kernels by smaller spaces. -/
namespace BinaryMM
open Matrix Module Compression Koszul
open scoped Classical
noncomputable section

variable {n : ℕ} {W : Plane n} {T : Space n}

theorem factor_cols (A : Mat F₂ n) :
    columns (LinearMap.range A.mulVecLin) = LinearMap.range (LinearMap.mulLeft F₂ A) := by
  ext B
  constructor
  · intro h
    have e (j : Fin n) : ∃ v, A.mulVecLin v = fun i => B i j := by
      have z := h (Pi.single j 1)
      rw [mulVecLin_apply,mulVec_single_one] at z
      exact z
    choose v hv using e
    refine ⟨Matrix.of fun i j => v j i,?_⟩
    ext i j
    exact congrFun (hv j) i
  · rintro ⟨C,rfl⟩ v
    exact ⟨C.mulVecLin v,mulVec_mulVec v A C⟩

@[simp] theorem columns_dim (W : Plane n) : finrank F₂ (columns W) = n * finrank F₂ W := by
  obtain ⟨A,rfl⟩ := Stable.encode W
  rw [factor_cols,rank_mulLeft]
  rfl

theorem trans_columns (W : Plane n) : transSpace (columns W) = rows W := by
  ext A; exact trans_mem

@[simp] theorem rows_dim (W : Plane n) : finrank F₂ (rows W) = n * finrank F₂ W := by
  rw [← trans_columns,trans_dim,columns_dim]

theorem cols_cap (T : Space n) : finrank F₂ T ≤ n * finrank F₂ (colSpan T) := by
  rw [← columns_dim]
  exact Submodule.finrank_mono (fun _ h => col_mem h)

theorem rows_cap (T : Space n) : finrank F₂ T ≤ n * finrank F₂ (rowSpan T) := by
  rw [← rows_dim]
  exact Submodule.finrank_mono (fun _ h => row_mem h)

theorem kills_col {A : Mat F₂ n} (h : ∀ B ∈ T, A * B = 0) : colSpan T ≤ LinearMap.ker A.mulVecLin := by
  apply iSup_le
  intro B
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,h _ B.property,zero_mulVec]

theorem kills_row {A : Mat F₂ n} (h : ∀ B ∈ T, A * Bᵀ = 0) : rowSpan T ≤ LinearMap.ker A.mulVecLin := by
  apply iSup_le
  intro B
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,h _ B.property,zero_mulVec]

theorem kill_mul {A B : Mat F₂ n} (ha : W ≤ LinearMap.ker A.mulVecLin)
    (hb : B ∈ columns W) : A * B = 0 := by
  ext i j
  have e : A.mulVecLin (B.mulVecLin (Pi.single j 1)) = 0 := ha (hb _)
  rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,mulVec_single_one] at e
  exact congrFun e i

namespace Parts
variable {ι σ : Type} [Fintype ι] [Fintype σ] (f : Parts n ι σ)

theorem kills (s : T ≤ f.raw) {A : Mat F₂ n} (ha : A ∈ f.H) :
    colSpan T ≤ LinearMap.ker A.mulVecLin :=
  kills_col fun _ hb => f.vanish ha (s hb)

theorem kills_swap (s : T ≤ f.swap.raw) {A : Mat F₂ n} (ha : A ∈ f.H) :
    colSpan T ≤ LinearMap.ker Aᵀ.mulVecLin :=
  f.swap.kills s (by rw [swap_H,trans_mem,transpose_transpose]; exact ha)

theorem H_cols (s : T ≤ f.raw) : transSpace f.H ≤ columns (perp (colSpan T)) := by
  intro A h
  have e := f.kills s (trans_mem.mp h)
  exact (show Aᵀ ∈ rows (perp (colSpan T)) from rows_perp.mpr fun _ hx => e hx) |>
    fun z => by change Aᵀᵀ ∈ columns _ at z; rwa [transpose_transpose] at z

theorem H_size (s : T ≤ f.raw) :
    finrank F₂ f.H + n*finrank F₂ (colSpan T) ≤ n^2 := by
  have e := Submodule.finrank_mono (f.H_cols s)
  rw [trans_dim,columns_dim] at e
  have he := congrArg (n * ·) (perp_dim (colSpan T))
  rw [mul_add] at he
  rw [sq]; omega

theorem Y_cols (s : T ≤ f.raw) : transSpace f.Y ≤ columns (perp (rowSpan T)) := by
  intro A h
  have hy : Aᵀ ∈ f.Y := trans_mem.mp h
  have van (B : Mat F₂ n) (hb : B ∈ T) : Aᵀ * Bᵀ = 0 := by
    apply pair_zero
    intro Z
    rw [← pair_first, f.cut _ _ _ (s hb)]
    exact Finset.sum_eq_zero fun j _ => by rw [mem_nulls.mp hy j,mul_zero]
  have z : Aᵀ ∈ rows (perp (rowSpan T)) :=
    rows_perp.mpr fun _ hx => kills_row van hx
  change Aᵀᵀ ∈ columns _ at z
  rwa [transpose_transpose] at z

end Parts
end
end BinaryMM
