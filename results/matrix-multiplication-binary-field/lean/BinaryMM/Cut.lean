import BinaryMM.Deletion

/-! Section 4, elimination in the active set. The pivot ensures that
    removing the output coordinates preserves the full B-list rank. -/
namespace BinaryMM
open Matrix Module Compression Koszul
open scoped Classical
noncomputable section

theorem pair_trans {n : ℕ} (X B : Mat F₂ n) : pairing n Xᵀ Bᵀ = pairing n X B := by
  rw [pair_eq,pair_eq,transpose_transpose,← trace_transpose (X * Bᵀ),
    transpose_mul,transpose_transpose,trace_mul_comm]

namespace Parts
variable {n : ℕ} {ι σ : Type} [Fintype ι] [Fintype σ] (f : Parts n ι σ)
    {D : Space n}

def removeS (D : Space n) := Deletion.pick f.S.c (columns (colSpan D))

theorem removeS_dim (D : Space n) :
    Fintype.card (f.removeS D).kept + n*finrank F₂ (colSpan D) =
      Fintype.card σ + finrank F₂ ↥(columns (colSpan D) ⊓ f.swap.raw) := by
  have e := (f.removeS D).balance
  rw [columns_dim] at e
  exact e

theorem active_rank (s : D ≤ f.swap.raw) :
    nulls (fun j : (f.removeS D).kept => f.S.b j.val) = f.raw := by
  apply (f.removeS D).keep_rank
  intro X hx B
  rw [← f.slice,pair_swap,kill_mul (f.kills_swap s (mem_nulls.mpr f.off)) hx,map_zero]

theorem corrected (s : D ≤ f.swap.raw) (A B X : Mat F₂ n) (ha : A ∈ f.H) :
    pairing n X (A * B) =
    ∑ i : (f.removeS D).kept, f.S.a i.val A * f.S.b i.val B *
      f.S.c i.val ((f.removeS D).adjust X) := by
  let d := f.removeS D
  have van : pairing n (X - d.adjust X) (A * B) = 0 := by
    rw [pair_swap,kill_mul (f.kills_swap s ha) (d.diff X),map_zero]
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at van
  rw [van,f.other A B _ ha,Terms.eval,← Fintype.sum_subtype_add_sum_subtype d.mask]
  have zero : ∑ i : d.removed, f.S.a i.val A * f.S.b i.val B * f.S.c i.val (d.adjust X) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [d.gone X j,mul_zero]
  rw [zero,zero_add]

def cutTerms (D : Space n) : Terms n (f.removeS D).kept where
  a j := preT (f.S.b j.val)
  b j := preT (f.S.a j.val)
  c j := preT ((f.S.c j.val).comp (f.removeS D).adjust)

def cutH (s : D ≤ f.swap.raw) : Restricted (transSpace f.H) (f.removeS D).kept :=
  (f.cutTerms D).toRestricted _ (by
    intro B A X ha
    rw [← pair_trans,transpose_mul,f.corrected s _ _ _ (trans_mem.mp ha)]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm (f.S.a _ _ )]; rfl)

theorem cutH_rank (s : D ≤ f.swap.raw) :
    listRank (f.cutH s).left + finrank F₂ f.raw = n^2 := by
  change listRank (fun i : (f.removeS D).kept => preT (f.S.b i.val)) + _ = _
  rw [rank_preT (fun i : (f.removeS D).kept => f.S.b i.val)]
  have he := nulls_dim (fun i : (f.removeS D).kept => f.S.b i.val)
  rwa [f.active_rank s] at he

theorem cutH_budget (s : D ≤ f.swap.raw) :
    budget (f.cutH s) + n^2 + n*finrank F₂ (colSpan D) =
    Fintype.card σ + finrank F₂ f.raw + finrank F₂ ↥(columns (colSpan D) ⊓ f.swap.raw) := by
  have bound : listRank (f.cutH s).left ≤ Fintype.card (f.removeS D).kept := by
    have e := (LinearMap.range (LinearMap.pi (f.cutH s).left)).finrank_le
    rw [finrank_pi] at e
    exact e
  have he := f.cutH_rank s
  have hl := f.removeS_dim D
  unfold budget
  omega

def Yterms : Terms n σ where
  a := f.S.b
  b i := preT (f.S.c i)
  c i := preT (f.S.a i)

def onY : Restricted (transSpace f.Y) σ :=
  f.Yterms.toRestricted _ (by
    intro B X A h
    have hy := mem_nulls.mp (show Xᵀ ∈ f.Y from trans_mem.mp h)
    have hz : f.I.eval Aᵀ B Xᵀ = 0 := Finset.sum_eq_zero fun j _ => by rw [hy j,mul_zero]
    rw [← pair_trans,transpose_mul,← pair_first,f.trilinear,hz,zero_add]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_assoc,mul_comm (f.S.a _ _)]; rfl)

end Parts
end
end BinaryMM
