import BinaryMM.Check
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! No assumption that the point is on the integer grid. Even a rounded
    split works because both neighbouring intervals contain the midpoint. -/
namespace BinaryMM.Check

structure Point where
  t : ℝ
  p : ℝ
  r : ℝ
  h : ℝ

def InBox (v : Point) (b : Box) : Prop :=
  b.t ≤ v.t ∧ v.t ≤ b.tMax ∧ b.p ≤ v.p ∧ v.p ≤ b.pMax ∧ b.r ≤ v.r ∧ v.r ≤ b.rMax

def InHeight (v : Point) (lo hi : Int) : Prop := lo ≤ v.h ∧ v.h ≤ hi

theorem in_split {v : Point} {b : Box} (h : InBox v b) :
    InBox v (split b).1 ∨ InBox v (split b).2 := by
  obtain ⟨hl,hu,pl,pu,rl,ru⟩ := h
  unfold split
  dsimp only
  split
  · rcases le_total v.t (↑((b.t+b.tMax)/2) : ℝ) with q|q
    · exact .inl ⟨hl,q,pl,pu,rl,ru⟩
    · exact .inr ⟨q,hu,pl,pu,rl,ru⟩
  · split
    · rcases le_total v.p (↑((b.p+b.pMax)/2) : ℝ) with q|q
      · exact .inl ⟨hl,hu,pl,q,rl,ru⟩
      · exact .inr ⟨hl,hu,q,pu,rl,ru⟩
    · rcases le_total v.r (↑((b.r+b.rMax)/2) : ℝ) with q|q
      · exact .inl ⟨hl,hu,pl,pu,rl,q⟩
      · exact .inr ⟨hl,hu,pl,pu,q,ru⟩

theorem inner_witness {v : Point} {b : Box} {fuel : ℕ} {lo hi : Int}
    (mem : InHeight v lo hi) (ok : inner b fuel lo hi = true) :
    ∃ l h : Int, InHeight v l h ∧ reject b l h = true := by
  induction fuel generalizing lo hi with
  | zero => simp [inner] at ok
  | succ n ih =>
    rw [inner] at ok
    split at ok
    · exact ⟨lo,hi,mem,by assumption⟩
    · split at ok
      · contradiction
      · obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp ok
        rcases le_total v.h (↑((lo+hi)/2) : ℝ) with h|h
        · exact ih ⟨mem.1,h⟩ a
        · exact ih ⟨h,mem.2⟩ c

/-- Two remaining kinds of arithmetic obligations, separated from traversal. -/
structure Survives (v : Point) : Prop where
  height : ∀ b, valid b = true → InBox v b → InHeight v (bounds b).1 (bounds b).2
  localTest : ∀ b l h, valid b = true → InBox v b → InHeight v l h → reject b l h = false

theorem Survives.not_leaf {v : Point} (hv : Survives v) {b : Box} (hb : InBox v b) :
    leaf b ≠ true := by
  intro ok
  have val : valid b = true := by
    by_cases good : valid b = true
    · exact good
    · simp [leaf, good] at ok
  have hh := hv.height b val hb
  simp only [leaf, val, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
  cases e : bounds b with
  | mk lo hi =>
    rw [e] at ok hh
    change InHeight v lo hi at hh
    dsimp only at ok
    split at ok
    · rename_i h
      have h' : (hi : ℝ) < lo := Int.cast_lt.mpr h
      exact h'.not_ge (hh.1.trans hh.2)
    · obtain ⟨l,h,mem,yes⟩ := inner_witness hh ok
      rw [hv.localTest b l h val hb mem] at yes
      contradiction

theorem Survives.not_check {v : Point} (hv : Survives v) {b : Box} {fuel : ℕ}
    (hb : InBox v b) : check fuel b ≠ true := by
  induction fuel generalizing b with
  | zero => simp [check]
  | succ n ih =>
    intro h
    rw [check, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with hl | ⟨ha,hb'⟩
    · exact hv.not_leaf hb hl
    · rcases in_split hb with h | h
      · exact ih h ha
      · exact ih h hb'

theorem Covered.excludes {b : Box} (hc : Covered b) {v : Point} (hv : Survives v) :
    ¬ InBox v b := by
  induction hc with
  | verified fuel ok => exact fun m => hv.not_check m ok
  | join _ _ ih1 ih2 => exact fun m => (in_split m).elim ih1 ih2

end BinaryMM.Check
