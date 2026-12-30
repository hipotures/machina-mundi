import BinaryMM.TupleTest

/-! Sparsify each tuple before taking its expectation.
    This avoids choosing a separate extremal tuple. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

open Finset Stable
open scoped BigOperators
variable {n d : ℕ} {ι : Type} [Fintype ι] {E : Space n} {V W : Plane n}

namespace Restricted
variable (g : Restricted E ι)
include g in
theorem sparse_count (strip : E ≤ columns W ⊔ rows V) (v : Fin d → E) :
    2*n*(∑ α : Fin d → F₂, (combo α v).val.rank) +
      2^d * (n * finrank F₂ (images v)) + 2^d*finrank F₂ E ≤
    2^d * (Fintype.card ι + (2^d+1)*n + n * finrank F₂ W + 2*n*finrank F₂ V) := by
  obtain ⟨L,hL,hU⟩ := sample_test v
  let K := Option (Fin d → F₂)
  let M : K → (Fin d → E) →ₗ[F₂] Mat F₂ n
    | none => L
    | some α => E.subtype.comp (combo α)
  obtain ⟨w,hw,sp⟩ := sparse_tuple g.right g.separates (m:=fun _ => n) M v
  have sm : (activeOn g.right w).card + finrank F₂ E ≤ Fintype.card ι + (2^d+1)*n := by
    refine sp.trans (Nat.add_le_add_left ?_ _)
    apply le_trans (b:=∑ _α : K, n)
    · exact sum_le_sum fun i _ => by simpa using rank_le_card_width (M i v)
    · simp [K,ZMod.card]
  have h1 : finrank F₂ (images v) ≤ finrank F₂ (images w) :=
    hL.symm.trans_le ((hw none).trans (hU w))
  have h2 : (∑ α : Fin d → F₂, (combo α v).val.rank) ≤
      ∑ α : Fin d → F₂, (combo α w).val.rank := sum_le_sum fun α _ => hw (some α)
  refine (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ h2)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1))) _).trans ?_
  have eq := g.combo_sum w strip
  linarith only [eq,Nat.mul_le_mul_left (2^d) sm]

include g in
theorem average_count (strip : E ≤ columns W ⊔ rows V) (d : ℕ) :
    2*n*((2:ℝ)^d-1)*meanRank E + 2^d * (n * sampleWidth d E) +
      2^d*(finrank F₂ E:ℝ) ≤
    2^d * ((Fintype.card ι:ℝ) + ((2:ℝ)^d+1)*n + n * (finrank F₂ W:ℝ) +
      2*n*(finrank F₂ V:ℝ)) := by
  let f := fun (B : E) => (B.val.rank:ℝ)
  let F := fun v : Fin d → E => ∑ α : Fin d → F₂, f (combo α v)
  have he : ((2:ℝ)^d-1)*meanRank E ≤ 𝔼 v, F v := by
    unfold F
    rw [expect_sum_comm, ← add_sum_erase _ _ (mem_univ 0)]
    refine le_add_of_nonneg_of_le (expect_nonneg fun _ _ => Nat.cast_nonneg _) ?_
    have e : (∑ α ∈ univ.erase (0 : Fin d → F₂), 𝔼 v : Fin d → E, f (combo α v)) =
        ∑ _α ∈ univ.erase (0 : Fin d → F₂), 𝔼 v, f v :=
      sum_congr rfl fun _ ha => expect_surj (combo_surj (mem_erase.mp ha).1) f
    rw [e,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
      Nat.cast_sub (Fintype.card_pos (α:=Fin d → F₂)), Fintype.card_fun,ZMod.card,Fintype.card_fin]
    simp [f,meanRank]
  have one (v : Fin d → E) :
      2*n*F v + 2^d * (n * (finrank F₂ (images v):ℝ)) + 2^d*(finrank F₂ E:ℝ) ≤
        2^d * ((Fintype.card ι:ℝ) + ((2:ℝ)^d+1)*n + n * (finrank F₂ W:ℝ) +
          2*n*(finrank F₂ V:ℝ)) := by
    unfold F f
    exact_mod_cast g.sparse_count strip v
  have avg := expect_le_expect (s:=univ) (fun v _ => one v)
  rw [expect_add_distrib,expect_add_distrib,← mul_expect,← mul_expect,← mul_expect,
    Fintype.expect_const,Fintype.expect_const] at avg
  unfold sampleWidth
  linarith only [avg,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*(n:ℝ))]

end Restricted
end
end BinaryMM
