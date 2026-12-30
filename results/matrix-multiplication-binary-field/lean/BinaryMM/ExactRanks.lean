import BinaryMM.Shorten

/-! The two substitutions may be made so that both list ranks of the
    final formula equal their lower bounds. -/
namespace BinaryMM
open Matrix Module Compression Koszul
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι] {E : Space n}

namespace Deletion
variable {b : ι → Form n} (d : Deletion b E)

theorem detected (A : Mat F₂ n) (ha : A ∈ E) (hz : ∀ i : d.removed, b i.val A = 0) :
    A ∈ nulls b := by
  let R := E ⊓ LinearMap.ker d.read
  have he : finrank F₂ (E.map d.read) = Fintype.card d.removed := by
    rw [← LinearMap.range_domRestrict,LinearMap.range_eq_top.mpr d.onto,finrank_top,finrank_pi]
  have h := rank_restrict E d.read
  rw [he] at h
  have eq : E ⊓ nulls b = R := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact fun _ hx => ⟨hx.1,funext fun j => mem_nulls.mp hx.2 j.val⟩
    · exact le_of_eq (Nat.add_left_cancel (h.trans d.count.symm))
  have inR : A ∈ R := ⟨ha,funext hz⟩
  rw [← eq] at inR
  exact inR.2

theorem adjusted {A : Mat F₂ n} (ha : A ∈ E) : d.adjust A ∈ nulls b := by
  have h := E.sub_mem ha (d.diff A)
  rw [sub_sub_cancel] at h
  exact d.detected _ h (d.gone A)

end Deletion

namespace Terms
variable {z : Terms n ι}

theorem Valid.trim_nulls (h : z.Valid E) :
    nulls (z.trim (z.firstDel E)).a = killers E := by
  refine le_antisymm (h.trim _ le_rfl).kills ?_
  intro A ha
  exact mem_nulls.mpr fun j => mem_nulls.mp ((z.firstDel E).adjusted ha) j.val

theorem Valid.first_nulls (h : z.Valid E) :
    nulls (z.shorten E).a = killers E := h.projected.trim_nulls

theorem Valid.last_nulls (h : z.Valid E) :
    nulls (z.shorten E).c = killers (transSpace E) := by
  refine le_antisymm h.shorten.mirror.kills ?_
  intro X hx
  have hc : X ∈ nulls (z.projected E).c := h.mirror.trim_nulls.symm ▸ hx
  exact mem_nulls.mpr fun j => mem_nulls.mp hc j.val

theorem Valid.first_exact (h : z.Valid E) :
    listRank (z.shorten E).a = n * finrank F₂ (colSpan E) := by
  have e := nulls_dim (z.shorten E).a
  rw [h.first_nulls] at e
  have f := killers_dim E
  omega

theorem Valid.last_exact (h : z.Valid E) :
    listRank (z.shorten E).c = n * finrank F₂ (rowSpan E) := by
  have e := nulls_dim (z.shorten E).c
  rw [h.last_nulls] at e
  have f := killers_dim (transSpace E)
  rw [trans_col] at f
  omega

end Terms

namespace Frame
variable (a : Frame n)
theorem valid : a.f.I.Valid a.T := fun A B X h => a.f.cut A B X (a.sub h)
abbrev rem := a.f.I.outDel a.T
abbrev first := (a.f.I.projected a.T).firstDel a.T
abbrev J := a.first.kept
abbrev Hp := nulls (a.f.I.projected a.T).a
abbrev short := a.f.I.shorten a.T
def leftShort : Restricted a.T a.J := a.short.toRestricted _ a.valid.shorten
def rightShort : Restricted (transSpace a.T) a.J :=
  a.short.mirror.toRestricted _ a.valid.shorten.mirror

theorem removed_count :
    Fintype.card a.rem.removed + finrank F₂ a.Y + n*finrank F₂ a.U = n^2 :=
  a.valid.out_count

theorem Hp_bound : finrank F₂ a.Hp + n*finrank F₂ a.P ≤ n^2 := by
  have e : Fintype.card a.first.removed + finrank F₂ a.Hp + n*finrank F₂ a.P = n^2 :=
    a.valid.projected.first_count
  omega

theorem length :
    Fintype.card a.J + Fintype.card a.rem.removed + n^2 =
    Fintype.card a.ι + n*finrank F₂ a.P + finrank F₂ a.Hp := by
  have e : Fintype.card a.first.removed + finrank F₂ a.Hp + n*finrank F₂ a.P = n^2 :=
    a.valid.projected.first_count
  have h : Fintype.card a.J + Fintype.card a.first.removed = Fintype.card a.rem.kept :=
    a.first.total
  have t := a.rem.total
  omega

theorem left_count : budget a.leftShort + n*finrank F₂ a.P = Fintype.card a.J := by
  have e := budget_eq a.leftShort
  change _ = _ + finrank F₂ (nulls (a.f.I.shorten a.T).a) at e
  rw [a.valid.first_nulls] at e
  have f := killers_dim a.T
  unfold P; omega

theorem right_count : budget a.rightShort + n*finrank F₂ a.U = Fintype.card a.J := by
  have e := budget_eq a.rightShort
  change _ = _ + finrank F₂ (nulls (a.f.I.shorten a.T).c) at e
  rw [a.valid.last_nulls] at e
  have f := killers_dim (transSpace a.T)
  rw [trans_col] at f
  unfold U; omega

end Frame
end
end BinaryMM
