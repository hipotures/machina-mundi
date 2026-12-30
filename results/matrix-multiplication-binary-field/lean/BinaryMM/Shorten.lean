import BinaryMM.SectionFour

/-! A common substitution for the input list and, after interchanging
    the first variable with the output, for the output list. -/
namespace BinaryMM
open Matrix Module Compression Koszul
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {E : Space n}

@[simp] theorem trans_twice (E : Space n) : transSpace (transSpace E) = E := by
  ext X; rw [trans_mem,trans_mem,transpose_transpose]

@[simp] theorem trans_col (E : Space n) : colSpan (transSpace E) = rowSpan E := by
  apply le_antisymm
  · apply Stable.cols_le
    intro A h
    have e := row_mem (trans_mem.mp h)
    change Aᵀᵀ ∈ columns (rowSpan E) at e
    rwa [transpose_transpose] at e
  · exact Stable.rows_le fun A h => col_mem (show Aᵀ ∈ transSpace E by
      rwa [trans_mem,transpose_transpose])

@[simp] theorem trans_row (E : Space n) : rowSpan (transSpace E) = colSpan E := by
  rw [← trans_col,trans_twice]

def killers (E : Space n) := rows (perp (colSpan E))

theorem killers_dim (E : Space n) : finrank F₂ (killers E) + n*finrank F₂ (colSpan E) = n^2 := by
  rw [killers,rows_dim,← mul_add,add_comm (finrank _ _),perp_dim,sq]

theorem killed_by {A B : Mat F₂ n} (ha : A ∈ killers E) (hb : B ∈ E) : A*B = 0 :=
  kill_mul (show colSpan E ≤ LinearMap.ker A.mulVecLin from
    fun _ hx => rows_perp.mp ha _ hx) (col_mem hb)

namespace Terms

def Valid (z : Terms n ι) (G : Space n) : Prop :=
  ∀ A B X, B ∈ G → pairing n X (A * B) = z.eval A B X

def mirror (z : Terms n ι) : Terms n ι where
  a := z.c
  b i := preT (z.b i)
  c := z.a

variable {z : Terms n ι}

theorem Valid.mirror (h : z.Valid E) : z.mirror.Valid (transSpace E) := by
  intro X B A hb
  have he := h A Bᵀ X (trans_mem.mp hb)
  rw [pair_first,transpose_transpose] at he
  rw [he]
  exact Finset.sum_congr rfl fun _ _ => by
    simp only [Terms.mirror,preT_apply]; ring

theorem Valid.kills (h : z.Valid E) : nulls z.a ≤ killers E := by
  intro A ha
  have e : ∀ B ∈ E, A*B = 0 := by
    intro B hb
    apply pair_zero
    intro X
    rw [h A B X hb]
    exact Finset.sum_eq_zero fun j _ => by rw [mem_nulls.mp ha j,zero_mul,zero_mul]
  exact rows_perp.mpr fun _ hv => kills_col e hv

theorem Valid.first_rank (h : z.Valid E) : n*finrank F₂ (colSpan E) ≤ listRank z.a := by
  have e := Submodule.finrank_mono h.kills
  have a := killers_dim E
  have b := nulls_dim z.a
  omega

theorem Valid.last_rank (h : z.Valid E) : n*finrank F₂ (rowSpan E) ≤ listRank z.c := by
  have e := h.mirror.first_rank
  rw [trans_col] at e
  exact e

def trim (z : Terms n ι) {U : Space n} (d : Deletion z.a U) : Terms n d.kept where
  a j := (z.a j.val).comp d.adjust
  b j := z.b j.val
  c j := z.c j.val

theorem Valid.trim (h : z.Valid E) {U : Space n} (d : Deletion z.a U)
    (hu : U ≤ killers E) : (z.trim d).Valid E := by
  intro A B X hb
  have e := killed_by (hu (d.diff A)) hb
  rw [Matrix.sub_mul,sub_eq_zero] at e
  rw [e,h _ _ _ hb,eval,← Fintype.sum_subtype_add_sum_subtype d.mask]
  have zero : ∑ i : d.removed, z.a i.val (d.adjust A) * z.b i.val B * z.c i.val X = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [d.gone A j,zero_mul,zero_mul]
  rw [zero,zero_add]
  rfl

def firstDel (z : Terms n ι) (E : Space n) := Deletion.pick z.a (killers E)

theorem Valid.first_count (h : z.Valid E) :
    Fintype.card (z.firstDel E).removed + finrank F₂ (nulls z.a) +
    n*finrank F₂ (colSpan E) = n^2 := by
  have e := (z.firstDel E).count
  rw [inf_eq_right.mpr h.kills] at e
  exact (congrArg (· + n*finrank F₂ (colSpan E)) e).trans (killers_dim E)

def outDel (z : Terms n ι) (E : Space n) := z.mirror.firstDel (transSpace E)

theorem Valid.out_count (h : z.Valid E) :
    Fintype.card (z.outDel E).removed + finrank F₂ (nulls z.c) +
    n*finrank F₂ (rowSpan E) = n^2 := by
  have e := h.mirror.first_count
  rw [trans_col] at e
  exact e

def projected (z : Terms n ι) (E : Space n) : Terms n (z.outDel E).kept :=
  (z.mirror.trim (z.outDel E)).mirror

theorem Valid.projected (h : z.Valid E) : (z.projected E).Valid E := by
  have e := (h.mirror.trim (z.outDel E) le_rfl).mirror
  rw [trans_twice] at e
  exact e

def shorten (z : Terms n ι) (E : Space n) :=
  (z.projected E).trim ((z.projected E).firstDel E)

theorem Valid.shorten (h : z.Valid E) : (z.shorten E).Valid E :=
  h.projected.trim _ le_rfl

end Terms
end
end BinaryMM
