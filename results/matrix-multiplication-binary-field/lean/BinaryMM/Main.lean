import BinaryMM.Reduction
import BinaryMM.Finite

/-! Theorem 1 and Corollary 2. The finite proof and the matrix
    reduction meet here, with no external hypotheses. -/
namespace BinaryMM
open Filter
open scoped ENNReal

/-- The formula length in (1.1) is precisely the ordinary bilinear rank.
    The pairing used to define Valid is tr(Xᵀ C). -/
theorem rank_eq_trilinear (n r : ℕ) :
    rank F₂ n ≤ r ↔ ∃ z : Terms n (Fin r), z.Valid ⊤ := by
  constructor
  · intro h
    obtain ⟨f⟩ := minimal F₂ n
    let e := Fin.castLEEmb h
    let a (j : Fin r) : Form n := if hj : j.val < rank F₂ n then f.left ⟨j.val,hj⟩ else 0
    let b (j : Fin r) : Form n := if hj : j.val < rank F₂ n then f.right ⟨j.val,hj⟩ else 0
    let c (j : Fin r) : Form n := if hj : j.val < rank F₂ n then pairing n (f.out ⟨j.val,hj⟩) else 0
    refine ⟨⟨a,b,c⟩,?_⟩
    intro A B X _
    rw [f.correct,map_sum,Terms.eval]
    have sub := Finset.subset_univ (Finset.univ.map e)
    rw [← Finset.sum_subset sub,Finset.sum_map]
    swap
    · intro j _ hj
      have off : ¬ j.val < rank F₂ n := fun h =>
        hj (Finset.mem_map.mpr ⟨⟨j.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩)
      simp only [a,off,↓reduceDIte,LinearMap.zero_apply,zero_mul]
    · apply Finset.sum_congr rfl
      intro i _
      have hi : (e i).val < rank F₂ n := i.isLt
      simp only [map_smul,smul_eq_mul,a,b,c,hi,↓reduceDIte]
      rw [pair_comm]
      rfl
  · rintro ⟨z,h⟩
    let g := z.toRestricted _ h
    exact Formula.upper (show Formula F₂ n r from
      ⟨z.a,z.b,g.out,fun A B => g.correct A ⟨B,Submodule.mem_top⟩⟩)

/-- Theorem 1. The constant 389/125 is exactly 3.112. -/
theorem binary_bound : Target F₂ := by
  by_contra bad
  obtain ⟨R,k,s,hi,hk,system⟩ := reduction bad
  exact (system.coefficient hk).not_ge hi

theorem binary_liminf :
    ENNReal.ofReal ((389 : ℝ) / 125) <
      liminf (fun n : ℕ => ENNReal.ofReal ((rank (ZMod 2) n : ℝ) / (n : ℝ)^2)) atTop :=
  binary_bound

/-- Corollary 2 for arbitrary commutative rings with a unital map to F₂. -/
theorem ring_bound {R : Type*} [CommRing R] (φ : R →+* F₂) : Target R :=
  transfer φ binary_bound

theorem integer_bound : Target ℤ := integer_transfer binary_bound

end BinaryMM
