import BinaryMM.Formula
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

/-! Sparse evaluation over the binary field, used in Sections 2, 3 and 6.
On subsets larger than the total degree the sum of evaluations vanishes
by pairing subsets that differ in a variable missing from the monomial. -/
namespace BinaryMM
open MvPolynomial Finset

variable {ι : Type*} [DecidableEq ι]

def restrictPoint (x : ι → F₂) (u : Finset ι) (i : ι) : F₂ := if i ∈ u then x i else 0

theorem cube_zero (p : MvPolynomial ι F₂) (x : ι → F₂) {s : Finset ι}
    (big : p.totalDegree < s.card) :
    ∑ t ∈ s.powerset, eval (restrictPoint x t) p = 0 := by
  simp_rw [eval_eq]
  rw [sum_comm]
  apply sum_eq_zero
  intro m hm
  have count : m.support.card ≤ p.totalDegree := by
    refine le_trans ?_ (le_totalDegree hm)
    unfold Finsupp.sum
    calc
      _ = ∑ _ ∈ m.support, 1 := by simp
      _ ≤ _ := sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  obtain ⟨i,ins,out⟩ := exists_mem_notMem_of_card_lt_card (count.trans_lt big)
  let f := fun t : Finset ι => p.coeff m * ∏ j ∈ m.support, restrictPoint x t j ^ m j
  have eq (t : Finset ι) : f (insert i t) = f t := by
    unfold f
    congr 1
    apply prod_congr rfl
    intro j hj
    have ne : j ≠ i := fun e => out (e ▸ hj)
    simp [restrictPoint,ne]
  change ∑ t ∈ s.powerset, f t = 0
  rw [← insert_erase ins, sum_powerset_insert (notMem_erase i s)]
  simp_rw [eq]
  exact CharTwo.add_self_eq_zero _

theorem sparse_eval [Fintype ι] (p : MvPolynomial ι F₂) (x : ι → F₂)
    (hx : eval x p ≠ 0) :
    ∃ y : ι → F₂, eval y p ≠ 0 ∧ (univ.filter fun i => y i ≠ 0).card ≤ p.totalDegree := by
  let good := univ.powerset.filter fun t => eval (restrictPoint x t) p ≠ 0
  have nonempty : good.Nonempty := by
    have e : restrictPoint x univ = x := by ext i; simp [restrictPoint]
    exact ⟨univ,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),by rwa [e]⟩⟩
  obtain ⟨s,hs,minimal⟩ := exists_min_image good Finset.card nonempty
  have ok := (mem_filter.mp hs).2
  refine ⟨restrictPoint x s,ok,le_trans (card_le_card (t:=s) ?_) ?_⟩
  · intro i hi
    by_contra hn
    exact (mem_filter.mp hi).2 (by simp [restrictPoint,hn])
  · by_contra! h
    have zero := cube_zero p x h
    rw [sum_eq_single s] at zero
    · exact ok zero
    · intro t hts ne
      by_contra nz
      have sub := mem_powerset.mp hts
      have le := minimal t (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),nz⟩)
      exact le.not_gt (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩))
    · simp

end BinaryMM
