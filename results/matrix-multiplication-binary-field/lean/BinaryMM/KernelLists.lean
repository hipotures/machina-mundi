import BinaryMM.UpperWidths

/-! Lemma 8. Separate those active indices on which the third
    form vanishes on the whole kernel. A coordinate deletion on this
    set bounds the possible loss of rank in the second list. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

variable {n : ℕ} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem intersect_cost (D : Space n) {Z : Type} [AddCommGroup Z] [Module F₂ Z]
    (L : Mat F₂ n →ₗ[F₂] Z) :
    finrank F₂ D ≤ finrank F₂ (LinearMap.range L) + finrank F₂ ↥(D ⊓ LinearMap.ker L) := by
  have he := Submodule.finrank_mono (show D.map L ≤ LinearMap.range L from by
    rintro _ ⟨x,_,rfl⟩
    exact LinearMap.mem_range_self _ _)
  exact (rank_restrict D L).symm.trans_le (Nat.add_le_add_right he _)

namespace Parts
variable (f : Parts n ι σ)

def absent (j : σ) : Prop := ∀ X ∈ f.Y, f.S.c j X = 0

abbrev mute := {j : σ // f.absent j}
abbrev live := {j : σ // ¬ f.absent j}
def muteC (i : f.mute) := f.S.c i.val
def liveB (i : f.live) := f.S.b i.val
def liveA (i : f.live) := f.S.a i.val
def liveC (i : f.live) := f.S.c i.val
def baseJ := Deletion.pick f.muteC ⊤

theorem partition : Fintype.card f.live + Fintype.card f.mute = Fintype.card σ := by
  have h := Fintype.card_le_of_injective (fun j : f.mute => j.val) Subtype.val_injective
  unfold live
  rw [Fintype.card_subtype_compl]
  exact Nat.sub_add_cancel h

theorem mute_count : Fintype.card f.baseJ.kept + listRank f.muteC = Fintype.card f.mute := by
  have h := f.baseJ.balance
  rw [finrank_top,finrank_matrix,Fintype.card_fin,finrank_self,mul_one,← sq,top_inf_eq] at h
  have e := nulls_dim f.muteC
  omega

theorem loss :
    finrank F₂ (nulls f.liveB) + listRank f.muteC ≤
      finrank F₂ f.raw + Fintype.card f.mute + n*f.pivot.rank := by
  let L := LinearMap.mulLeft F₂ f.pivot
  let G := nulls f.liveB ⊓ LinearMap.ker L
  let b := fun i : f.baseJ.kept => f.S.b i.val.val
  have inc : G ⊓ nulls b ≤ f.raw := by
    intro B h
    apply mem_nulls.mpr
    intro j
    by_cases hj : f.absent j
    · let i : f.mute := ⟨j,hj⟩
      by_cases hi : f.baseJ.mask i
      · let k : f.baseJ.removed := ⟨i,hi⟩
        obtain ⟨X,hX⟩ := f.baseJ.onto (Pi.single k 1)
        have eq := f.slice B X.val
        rw [show f.pivot * B = 0 from h.1.2,map_zero,
          ← Fintype.sum_subtype_add_sum_subtype f.absent] at eq
        have off : ∑ i : f.live, f.S.b i.val B * f.S.c i.val X.val = 0 :=
          Finset.sum_eq_zero fun i _ => by
            rw [show f.S.b i.val B = 0 from mem_nulls.mp h.1.1 i,zero_mul]
        rw [off,add_zero,← Fintype.sum_subtype_add_sum_subtype f.baseJ.mask] at eq
        have off' : ∑ i : f.baseJ.kept, f.S.b i.val.val B * f.S.c i.val.val X.val = 0 :=
          Finset.sum_eq_zero fun i _ => by
            rw [show f.S.b i.val.val B = 0 from mem_nulls.mp h.2 i,zero_mul]
        rw [off',add_zero] at eq
        have val (a : f.baseJ.removed) :
            f.S.c a.val.val X.val = (Pi.single k 1 : f.baseJ.removed → F₂) a := congrFun hX a
        change 0 = ∑ a : f.baseJ.removed, f.S.b a.val.val B * f.S.c a.val.val X.val at eq
        simpa only [val,Pi.single_apply,mul_ite,mul_one,mul_zero,
          Finset.sum_ite_eq',Finset.mem_univ,ite_true] using eq.symm
      · exact mem_nulls.mp h.2 ⟨i,hi⟩
    · exact mem_nulls.mp h.1.1 ⟨j,hj⟩
  have h1 := intersect_cost (nulls f.liveB) L
  rw [rank_mulLeft] at h1
  have h2 := nulls_cost G b
  have h3 := Submodule.finrank_mono inc
  have h4 := f.mute_count
  unfold G L at *
  omega

end Parts
end
end BinaryMM
