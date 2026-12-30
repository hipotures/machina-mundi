import BinaryMM.KernelLists

/-! The quotient step in the coupling estimate uses only binary
    vectors. Choose the test X separately for each deleted coordinate. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

variable {n : ℕ} {ι σ : Type} [Fintype ι] [Fintype σ]

namespace Parts
variable (f : Parts n ι σ)
abbrev orth := columns (perp (colSpan f.Y))
def baseK := Deletion.pick f.liveA f.orth

theorem live_eval (A B X : Mat F₂ n) (hx : X ∈ f.Y) :
    pairing n X (A*B) = ∑ j : f.live, f.liveA j A * f.liveB j B * f.liveC j X := by
  have off : f.I.eval A B X = 0 := Finset.sum_eq_zero fun j _ =>
    by rw [mem_nulls.mp hx j,mul_zero]
  rw [f.trilinear,off,zero_add,Terms.eval,← Fintype.sum_subtype_add_sum_subtype f.absent]
  have zero : ∑ i : f.mute, f.S.a i.val A * f.S.b i.val B * f.S.c i.val X = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [i.property X hx,mul_zero]
  rw [zero,zero_add]
  rfl

theorem ortho_pair {A X : Mat F₂ n} (ha : A ∈ f.orth) (hx : X ∈ f.Y) (B) :
    pairing n X (A*B) = 0 := by
  have e : Aᵀ ∈ rows (perp (colSpan f.Y)) := by
    change Aᵀᵀ ∈ columns _
    rwa [transpose_transpose]
  rw [pair_swap,kill_mul (show colSpan f.Y ≤ LinearMap.ker Aᵀ.mulVecLin from
    fun _ h => rows_perp.mp e _ h) (col_mem hx),map_zero]

theorem keep_live : nulls (fun j : f.baseK.kept => f.liveB j.val) = nulls f.liveB := by
  ext B
  rw [mem_nulls,mem_nulls]
  refine ⟨?_,fun h j => h j.val⟩
  intro h i
  by_cases hi : f.baseK.mask i
  · let k : f.baseK.removed := ⟨i,hi⟩
    obtain ⟨A,hA⟩ := f.baseK.onto (Pi.single k 1)
    have nz : ¬ ∀ X ∈ f.Y, f.liveC i X = 0 := i.property
    push Not at nz
    obtain ⟨X,hx,he⟩ := nz
    have eq := f.live_eval A.val B X hx
    rw [f.ortho_pair A.property hx,← Fintype.sum_subtype_add_sum_subtype f.baseK.mask] at eq
    have zero : ∑ j : f.baseK.kept, f.liveA j.val A.val * f.liveB j.val B * f.liveC j.val X = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [h j,mul_zero,zero_mul]
    rw [zero,add_zero] at eq
    have val (j : f.baseK.removed) :
        f.liveA j.val A.val = (Pi.single k 1 : f.baseK.removed → F₂) j := congrFun hA j
    change 0 = ∑ j : f.baseK.removed, f.liveA j.val A.val * f.liveB j.val B * f.liveC j.val X at eq
    have mul : f.liveB i B * f.liveC i X = 0 := by
      simpa only [val,Pi.single_apply,ite_mul,one_mul,zero_mul,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true] using eq.symm
    exact (mul_eq_zero.mp mul).resolve_right he
  · exact h ⟨i,hi⟩

def trimmedY : Terms n f.baseK.kept where
  a j := f.liveB j.val
  b j := preT (f.liveC j.val)
  c j := preT ((f.liveA j.val).comp f.baseK.adjust)

theorem trimmed_valid : f.trimmedY.Valid (transSpace f.Y) := by
  intro B X A h
  have hx := trans_mem.mp h
  have e := f.ortho_pair (f.baseK.diff Aᵀ) hx B
  rw [Matrix.sub_mul,map_sub,sub_eq_zero] at e
  rw [← pair_trans,transpose_mul,← pair_first,e,f.live_eval _ _ _ hx,
    ← Fintype.sum_subtype_add_sum_subtype f.baseK.mask]
  have zero : ∑ j : f.baseK.removed, f.liveA j.val (f.baseK.adjust Aᵀ) *
      f.liveB j.val B * f.liveC j.val Xᵀ = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [f.baseK.gone _ i,zero_mul,zero_mul]
  rw [zero,zero_add]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc,mul_comm (f.liveA _ _)]; rfl

def finalY := f.trimmedY.toRestricted _ f.trimmed_valid

theorem trim_budget :
    budget f.finalY + Fintype.card f.baseK.removed + listRank f.muteC + n^2 ≤
      Fintype.card σ + finrank F₂ f.raw + n*f.pivot.rank := by
  have h := budget_eq f.finalY
  change _ = _ + finrank F₂ (nulls (fun j : f.baseK.kept => f.liveB j.val)) at h
  rw [f.keep_live] at h
  have h1 := f.baseK.total
  have h2 := f.partition
  have h3 := f.loss
  omega

end Parts
end
end BinaryMM
