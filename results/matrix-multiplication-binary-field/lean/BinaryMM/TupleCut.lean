import BinaryMM.Direct

/-! The finite counting argument for (6.5). Delete first-list
    coordinates on the common active set. For every binary sum the
    correction to the output belongs to the same row strip. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

open Finset Stable
variable {n d : ℕ} {ι : Type} [Fintype ι] {E : Space n} {V W : Plane n}

theorem rank_mod (L : Mat F₂ n →ₗ[F₂] Mat F₂ n) (b : ι → Form n) (V : Space n)
    (h : ∀ A ∈ nulls b, L A ∈ V) :
    finrank F₂ (LinearMap.range L) ≤ Fintype.card ι + finrank F₂ V := by
  have lower := nulls_dim b
  have max := (LinearMap.range (LinearMap.pi b)).finrank_le
  rw [finrank_pi] at max
  change listRank b ≤ _ at max
  have eq := L.finrank_range_add_finrank_ker
  rw [finrank_matrix,finrank_self,Fintype.card_fin,mul_one,← sq] at eq
  have e := rank_restrict (nulls b) L
  have ker := Submodule.finrank_mono (show nulls b ⊓ LinearMap.ker L ≤ _ from inf_le_right)
  have im := Submodule.finrank_mono (show (nulls b).map L ≤ V from by
    rintro _ ⟨A,ha,rfl⟩
    exact h A ha)
  omega

theorem product_in_rows {A B : Mat F₂ n} (ha : A ∈ rows (perp W))
    (hb : B ∈ columns W ⊔ rows V) : A*B ∈ rows V := by
  obtain ⟨C,hc,D,hd,rfl⟩ := Submodule.mem_sup.mp hb
  have z : A*C = 0 := kill_mul (show W ≤ LinearMap.ker A.mulVecLin from
    fun _ h => rows_perp.mp ha _ h) hc
  rw [Matrix.mul_add,z,zero_add]
  change (A*D)ᵀ ∈ columns V
  rw [transpose_mul]
  exact fun x => hd (Aᵀ.mulVecLin x) |>
    fun h => by rw [mulVecLin_mul]; exact h

namespace Restricted
variable (g : Restricted E ι) (v : Fin d → E)

abbrev hits := {j : ι // ∃ i, g.right j (v i) ≠ 0}
def delete (W : Plane n) := Deletion.pick (fun j : g.hits v => g.left j.val) (rows (perp W))
abbrev rest (W : Plane n) := (g.delete v W).kept
def afterCut (W : Plane n) (j : g.rest v W) := g.right j.val.val

theorem hit_count : Fintype.card (g.hits v) = (activeOn g.right v).card :=
  by
    unfold activeOn
    rw [← Fintype.card_subtype]

theorem joint_removed (W : Plane n) : n*finrank F₂ (images v) ≤
    Fintype.card (g.delete v W).removed + n*finrank F₂ W := by
  have ker : nulls (fun j : g.hits v => g.left j.val) ≤ rows (perp (images v)) := by
    intro A ha
    apply rows_perp.mpr
    have le : images v ≤ LinearMap.ker A.mulVecLin := by
      apply iSup_le
      intro i
      have h : A*(v i).val = 0 := by
        rw [g.correct]
        apply sum_eq_zero
        intro j _
        by_cases nz : g.right j (v i) ≠ 0
        · have e : g.left j A = 0 := mem_nulls.mp ha ⟨j,i,nz⟩
          rw [e,zero_mul,zero_smul]
        · rw [not_not.mp nz,mul_zero,zero_smul]
      rintro _ ⟨x,rfl⟩
      rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,h,zero_mulVec]
    exact fun _ hx => le hx
  have lo : Fintype.card (g.delete v W).removed +
      finrank F₂ ↥(rows (perp W) ⊓ nulls (fun j : g.hits v => g.left j.val)) =
      finrank F₂ (rows (perp W)) := (g.delete v W).count
  have hi := Submodule.finrank_mono (inf_le_of_right_le (a:=rows (perp W)) ker)
  rw [rows_dim] at lo hi
  have e (U : Plane n) : n*finrank F₂ U + n*finrank F₂ (perp U) = n*n := by
    rw [← mul_add,perp_dim]
  have hW := e W
  have hI := e (images v)
  omega

theorem combo_weight (strip : E ≤ columns W ⊔ rows V) (α : Fin d → F₂) :
    n * (combo α v).val.rank ≤ weight (g.afterCut v W) (combo α v) + n*finrank F₂ V := by
  let C := combo α v
  let D := g.delete v W
  let active := {j : g.rest v W // g.afterCut v W j C ≠ 0}
  let b := fun j : active => (g.left j.val.val.val).comp D.adjust
  have vanish (A) (ha : A ∈ nulls b) : D.adjust A * C.val = 0 := by
    rw [g.correct]
    apply sum_eq_zero
    intro i _
    by_cases h : g.right i C = 0
    · rw [h,mul_zero,zero_smul]
    have activeI : ∃ j, g.right i (v j) ≠ 0 := by
      by_contra! h0
      apply h
      simp [C,combo_apply,map_sum,map_smul,h0]
    let j : g.hits v := ⟨i,activeI⟩
    have e : g.left i (D.adjust A) = 0 := by
      by_cases hj : D.mask j
      · exact D.gone A ⟨j,hj⟩
      · exact mem_nulls.mp ha ⟨⟨j,hj⟩,h⟩
    rw [e,zero_mul,zero_smul]
  have bound := rank_mod (LinearMap.mulRight F₂ C.val) b (rows V) fun A ha => by
    have he := product_in_rows (D.diff A) (strip C.property)
    rw [Matrix.sub_mul,vanish A ha,sub_zero] at he
    exact he
  rw [rank_mulRight,rows_dim,Fintype.card_subtype] at bound
  exact bound

theorem combo_sum (strip : E ≤ columns W ⊔ rows V) :
    2*n*(∑ α : Fin d → F₂, (combo α v).val.rank) +
      2^d * (n * finrank F₂ (images v)) ≤
    2^d * ((activeOn g.right v).card + n * finrank F₂ W + 2*n*finrank F₂ V) := by
  have e := sum_le_sum (s:=univ) (fun α _ => g.combo_weight v strip α)
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,
    ZMod.card,Fintype.card_fin] at e
  have h := Nat.mul_le_mul_left 2 e
  rw [mul_add,activity,Fintype.card_fin] at h
  have bound : (activeOn (g.afterCut v W) v).card ≤ Fintype.card (g.rest v W) :=
    card_le_univ _
  have sub : (activeOn (g.afterCut v W) v).card + n * finrank F₂ (images v) ≤
      (activeOn g.right v).card + n * finrank F₂ W := by
    apply (Nat.add_le_add bound (g.joint_removed v W)).trans
    rw [← add_assoc,(g.delete v W).total,g.hit_count]
  have k := Nat.mul_le_mul_left (2^d) sub
  linarith only [h,k]

end Restricted
end
end BinaryMM
