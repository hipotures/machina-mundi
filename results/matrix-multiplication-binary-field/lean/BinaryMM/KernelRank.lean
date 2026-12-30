import BinaryMM.KernelCut

/-! Count the rank used by the opposite kernel on the same active
    indices. Restrict A to the column space orthogonal to the support of Y. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

variable {n : ℕ} {ι σ : Type} [Fintype ι] [Fintype σ]

omit [Fintype ι] in
theorem ann_bound {Z : Space n} (b : ι → Form n)
    (h : ∀ A ∈ Z, ∀ X ∈ nulls b, pairing n X A = 0) : finrank F₂ Z ≤ listRank b := by
  have he : Z.map (pairing n).toLinearMap ≤ (nulls b).dualAnnihilator := by
    rintro _ ⟨A,hA,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr fun X hx => by
      change pairing n A X = 0
      rw [pair_comm,h A hA X hx]
  have e := Submodule.finrank_mono he
  rw [← (Submodule.equivMapOfInjective _ (pairing n).injective Z).finrank_eq] at e
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (nulls b)
  rw [finrank_matrix,Fintype.card_fin,finrank_self,mul_one,← sq] at h1
  exact e.trans_eq (Nat.add_left_cancel (h1.trans ((add_comm _ _).trans (nulls_dim b)).symm))

namespace Parts
variable (f : Parts n ι σ)

theorem mute_only {A B X : Mat F₂ n} (ha : A ∈ nulls f.liveA)
    (hb : B ∈ f.swap.Y) (hx : X ∈ nulls f.muteC) : pairing n X (A*B) = 0 := by
  have off : f.I.eval A B X = 0 := Finset.sum_eq_zero fun j _ =>
    by rw [show f.I.b j B = 0 from mem_nulls.mp hb j,mul_zero,zero_mul]
  rw [f.trilinear,off,zero_add,Terms.eval,← Fintype.sum_subtype_add_sum_subtype f.absent]
  have zero : ∑ i : f.mute, f.S.a i.val A * f.S.b i.val B * f.S.c i.val X = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [show f.S.c i.val X = 0 from mem_nulls.mp hx i,mul_zero]
  rw [zero,zero_add]
  exact Finset.sum_eq_zero fun i _ => by
    rw [show f.S.a i.val A = 0 from mem_nulls.mp ha i,zero_mul,zero_mul]

theorem cross_rank {B : Mat F₂ n} (hb : B ∈ f.swap.Y) :
    finrank F₂ (perp (colSpan f.Y)) * B.rank ≤
      Fintype.card f.baseK.removed + listRank f.muteC := by
  let G := f.orth ⊓ nulls f.liveA
  let L := LinearMap.mulRight F₂ B
  have im : finrank F₂ (G.map L) ≤ listRank f.muteC := by
    apply ann_bound
    rintro _ ⟨A,ha,rfl⟩ X hx
    exact f.mute_only ha.2 hb hx
  let U := LinearMap.range B.mulVecLin
  let W := perp (colSpan f.Y)
  have ker : G ⊓ LinearMap.ker L ≤ rows (perp U) := by
    intro A ha
    apply rows_perp.mpr
    rintro _ ⟨x,rfl⟩
    rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,show A*B = 0 from ha.2,zero_mulVec]
  have he := rectangle_cap (show G ⊓ LinearMap.ker L ≤ columns W from fun _ h => h.1.1) ker
  have count : Fintype.card f.baseK.removed + finrank F₂ G = n*finrank F₂ W :=
    f.baseK.count.trans (columns_dim W)
  have e := rank_restrict G L
  have eq : finrank F₂ W * B.rank + finrank F₂ W * finrank F₂ (perp U) = n*finrank F₂ W := by
    rw [← mul_add,show B.rank = finrank F₂ U from rfl,perp_dim,mul_comm]
  change finrank F₂ W * B.rank ≤ _
  omega

theorem kernel_budget {B : Mat F₂ n} (hb : B ∈ f.swap.Y) :
    budget f.finalY + finrank F₂ (perp (colSpan f.Y))*B.rank + n^2 ≤
      Fintype.card σ + finrank F₂ f.raw + n*f.pivot.rank := by
  have e := f.cross_rank hb
  have h := f.trim_budget
  omega

end Parts
end
end BinaryMM
