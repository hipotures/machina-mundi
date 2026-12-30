import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! Ordinary bilinear multiplication. No bound on additions is part of the model. -/
namespace BinaryMM
open Matrix Module

abbrev Mat (R : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) R
abbrev F₂ := ZMod 2

/-- A list of products of linear forms, as in equation (1.1). -/
structure Formula (R : Type*) [CommRing R] (n r : ℕ) where
  left : Fin r → (Mat R n →ₗ[R] R)
  right : Fin r → (Mat R n →ₗ[R] R)
  out : Fin r → Mat R n
  correct : ∀ A B, A * B = ∑ i, (left i A * right i B) • out i

variable {R S : Type*} [CommRing R] [CommRing S] {n r : ℕ}

/-- The coefficient tensor, with the output indices in matrix order. -/
def CoeffLE (R : Type*) [CommRing R] (n r : ℕ) : Prop :=
  ∃ a b c : Fin r → (Fin n × Fin n) → R, ∀ x y z,
    (if x.2 = y.1 ∧ x.1 = z.1 ∧ y.2 = z.2 then 1 else 0) =
    ∑ i, a i x * b i y * c i z

theorem Formula.coeff (f : Formula R n r) : CoeffLE R n r := by
  refine ⟨fun i x => f.left i (single x.1 x.2 1),
          fun i y => f.right i (single y.1 y.2 1),
          fun i z => f.out i z.1 z.2, ?_⟩
  rintro ⟨i,j⟩ ⟨k,l⟩ ⟨p,q⟩
  have eq := congrArg (fun M : Mat R n => M p q)
    (f.correct (single i j 1) (single k l 1))
  by_cases h : j = k
  · subst k
    simpa [Matrix.single_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using eq
  · rw [single_mul_single_of_ne _ _ _ _ h] at eq
    simpa [h, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using eq

def fromEntries (a : (Fin n × Fin n) → R) : Mat R n →ₗ[R] R :=
  ∑ i : Fin n, ∑ j : Fin n, a (i,j) • entryLinearMap R R i j

@[simp] theorem fromEntries_single (a : (Fin n × Fin n) → R) (i j : Fin n) (v : R) :
    fromEntries a (single i j v) = a (i,j) * v := by
  simp [fromEntries, LinearMap.sum_apply, Matrix.single_apply, ite_and]

theorem CoeffLE.formula (h : CoeffLE R n r) : Nonempty (Formula R n r) := by
  obtain ⟨a,b,c,h⟩ := h
  let C : Fin r → Mat R n := fun i => Matrix.of fun p q => c i (p,q)
  refine ⟨⟨fun i => fromEntries (a i), fun i => fromEntries (b i), C, ?_⟩⟩
  intro A B
  induction A using Matrix.induction_on' with
  | h_zero => simp
  | h_add A A' ha ha' => simp only [add_mul, map_add, add_smul, Finset.sum_add_distrib, ha, ha']
  | h_std_basis i j v =>
    induction B using Matrix.induction_on' with
    | h_zero => simp
    | h_add B B' hb hb' => simp only [mul_add, map_add, add_smul, Finset.sum_add_distrib, hb, hb']
    | h_std_basis k l w =>
      ext p q
      simp only [fromEntries_single, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, C, of_apply]
      have he := congrArg (fun s : R => s * (v*w)) (h (i,j) (k,l) (p,q))
      rw [Finset.sum_mul] at he
      simp only [ite_mul, one_mul, zero_mul] at he
      calc
        _ = (if j = k ∧ i = p ∧ l = q then v*w else 0) := by
          by_cases hj : j = k
          · subst k
            simp [Matrix.single_apply]
          · rw [single_mul_single_of_ne _ _ _ _ hj]
            simp [hj]
        _ = _ := he.trans (Finset.sum_congr rfl fun s _ => by ring)

/-- Transport needs only a unital ring map. Evaluation on matrix units avoids
    any appeal to a polynomial identity principle over a finite field. -/
theorem CoeffLE.map (h : CoeffLE R n r) (φ : R →+* S) : CoeffLE S n r := by
  obtain ⟨a,b,c,h⟩ := h
  refine ⟨fun i x => φ (a i x), fun i x => φ (b i x), fun i x => φ (c i x), ?_⟩
  intro x y z
  simpa only [map_sum, map_mul, apply_ite φ, map_one, map_zero] using congrArg φ (h x y z)

theorem formula_exists (R : Type*) [CommRing R] (n : ℕ) :
    ∃ r, Nonempty (Formula R n r) := by
  let J := Fin n × Fin n × Fin n
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, ⟨⟨fun i => entryLinearMap R R (e i).1 (e i).2.1,
     fun i => entryLinearMap R R (e i).2.1 (e i).2.2, fun i => single (e i).1 (e i).2.2 1, ?_⟩⟩⟩
  intro A B
  simp only [Matrix.entryLinearMap_apply]
  rw [Equiv.sum_comp e (fun x : J => (A x.1 x.2.1 * B x.2.1 x.2.2) •
     (single x.1 x.2.2 1 : Mat R n))]
  ext i k
  simp [J, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.single_apply, ite_and]

open scoped Classical in
noncomputable def rank (R : Type*) [CommRing R] (n : ℕ) : ℕ :=
  Nat.find (formula_exists R n)

theorem minimal (R : Type*) [CommRing R] (n : ℕ) : Nonempty (Formula R n (rank R n)) := by
  classical
  exact Nat.find_spec (formula_exists R n)

theorem Formula.upper (f : Formula R n r) : rank R n ≤ r := by
  classical
  exact Nat.find_min' (formula_exists R n) ⟨f⟩

theorem rank_map (φ : R →+* S) (n : ℕ) : rank S n ≤ rank R n := by
  obtain ⟨f⟩ := minimal R n
  obtain ⟨g⟩ := (f.coeff.map φ).formula
  exact g.upper

theorem rank_integer (n : ℕ) : rank F₂ n ≤ rank ℤ n :=
  rank_map (Int.castRingHom F₂) n

def Formula.firstList (f : Formula R n r) : Mat R n →ₗ[R] Fin r → R :=
  LinearMap.pi f.left

theorem Formula.first_injective (f : Formula R n r) : Function.Injective f.firstList := by
  intro A A' h
  rw [← Matrix.mul_one A, ← Matrix.mul_one A', f.correct, f.correct]
  exact Finset.sum_congr rfl fun i _ => by rw [show f.left i A = f.left i A' from congrFun h i]

theorem Formula.area [Nontrivial R] (f : Formula R n r) : n ^ 2 ≤ r := by
  simpa [finrank_matrix, finrank_pi, pow_two] using
    LinearMap.finrank_le_finrank_of_injective f.first_injective

end BinaryMM
