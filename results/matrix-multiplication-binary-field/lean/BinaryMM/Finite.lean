import BinaryMM.System
import BinaryMM.Generated.Full

namespace BinaryMM.Check

/-- A real point inside the original box must fail a height or local test.
    All coordinates, including height, use the same scale as the checker. -/
theorem no_survivor {v : Point} (hv : InBox v start) : ¬ Survives v :=
  fun hs => covered.excludes hs hv

/-- For every scalar candidate one can exhibit a rejected test on
    real coordinates and a containing height interval. -/
theorem SliceData.rejected {v : Point} {k u q : ℝ} (a : SliceData v k u q) :
    ∃ b l h, valid b = true ∧ InBox v b ∧ InHeight v l h ∧ reject b l h = true := by
  by_contra! h
  refine no_survivor a.initial ⟨a.height, ?_⟩
  intro b l hi val mem hm
  exact Bool.eq_false_iff.mpr (h b l hi val mem hm)

/-- Finite verification of Section 8, including all rounding and local
    tests. The hypotheses are real scalar inequalities from Sections 4–7.
    There is no hypothesis on any computed boolean. -/
theorem exclude_scalar {v : Point} {k u q rd : ℝ} {s d : Side} {x z : ℝ}
    (a : ScalarData v k u q rd s d x z) : False := by
  obtain ⟨b,l,h,_,mem,hh,ok⟩ := a.toSliceData.rejected
  rw [a.localTest b l h mem hh] at ok
  contradiction

end BinaryMM.Check

namespace BinaryMM

/-- The conclusion of the real-variable optimization in Section 8. -/
theorem Limits.coefficient {R k t u p q h r rd x z : ℝ} {s d : Check.Side}
    (a : Limits k t u p q h r rd x z s d) (hk : k = R/2 - 1) :
    389/125 < R := by
  by_contra! hR
  exact Check.exclude_scalar (a.scale_data (by linarith))

end BinaryMM
