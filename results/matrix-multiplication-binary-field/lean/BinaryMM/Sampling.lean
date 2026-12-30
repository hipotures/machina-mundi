import BinaryMM.Coordinates
import BinaryMM.Balance

/-! Binary sums of samples. Uniformity uses only translations of finite sets. -/
namespace BinaryMM
open Finset
open scoped BigOperators
noncomputable section
variable {V J ι : Type} [AddCommGroup V] [Module F₂ V] [Fintype J] [Fintype ι]

def combo (α : J → F₂) : (J → V) →ₗ[F₂] V :=
  ∑ j, α j • LinearMap.proj j

theorem combo_apply (α : J → F₂) (v : J → V) :
    combo α v = ∑ j, α j • v j := by simp [combo,LinearMap.sum_apply]

theorem combo_surj {α : J → F₂} (h : α ≠ 0) :
    Function.Surjective (combo α : (J → V) →ₗ[F₂] V) := by
  classical
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  have ha := (binary_cases (α j)).resolve_left hj
  intro x
  refine ⟨Pi.single j x,?_⟩
  rw [combo_apply,sum_eq_single j]
  · simp [ha]
  · intro i _ ne
    simp [Pi.single_eq_of_ne ne]
  · simp

theorem expect_surj {U : Type} [AddCommGroup U] [Module F₂ U] [Fintype U]
    [Fintype V] {L : U →ₗ[F₂] V} (h : Function.Surjective L) (f : V → ℝ) :
    (𝔼 z : U, f (L z)) = 𝔼 v, f v := by
  have shift (v : V) :
      (𝔼 z : U, f (L z + v)) = 𝔼 z : U, f (L z) := by
    obtain ⟨z,rfl⟩ := h v
    exact Fintype.expect_equiv (Equiv.addRight z) _ _ (fun x => by
      change f (L x + L z) = f (L (x+z))
      rw [map_add])
  have shift' (z : U) : (𝔼 v, f (L z + v)) = 𝔼 v, f v :=
    Fintype.expect_equiv (Equiv.addLeft (L z)) _ _ (fun _ => rfl)
  have e := expect_comm univ univ (fun (v : V) (z : U) => f (L z + v))
  simpa only [shift,shift',Fintype.expect_const] using e

theorem good_sample [Fintype V] (J : Type) [Fintype J] [DecidableEq J] (f : V → ℝ)
    (hf : 0 ≤ f 0) :
    ∃ z : J → V, ((2:ℝ)^Fintype.card J-1) * (𝔼 v, f v) ≤
      ∑ α : J → F₂, f (combo α z) := by
  have h : ((2:ℝ)^Fintype.card J-1) * (𝔼 v, f v) ≤
      𝔼 z : J → V, ∑ α : J → F₂, f (combo α z) := by
    rw [expect_sum_comm, ← add_sum_erase _ _ (mem_univ 0)]
    have z : combo (0 : J → F₂) = (0 : (J → V) →ₗ[F₂] V) := by simp [combo]
    rw [z]
    simp only [LinearMap.zero_apply,Fintype.expect_const]
    apply le_add_of_nonneg_of_le hf
    have e : (∑ α ∈ univ.erase (0 : J → F₂), 𝔼 z : J → V, f (combo α z)) =
        ∑ _α ∈ univ.erase (0 : J → F₂), 𝔼 v, f v :=
      sum_congr rfl fun _ ha => expect_surj (combo_surj (mem_erase.mp ha).1) f
    rw [e,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
      Nat.cast_sub (Fintype.card_pos (α:=J → F₂)), Fintype.card_fun,ZMod.card]
    simp
  obtain ⟨z,_,hz⟩ := exists_le_of_le_expect univ_nonempty h
  exact ⟨z,hz⟩

def weight (b : ι → V →ₗ[F₂] F₂) (v : V) : ℕ := (univ.filter fun i => b i v ≠ 0).card

theorem activity [DecidableEq J] (b : ι → V →ₗ[F₂] F₂) (z : J → V) :
    2 * ∑ α : J → F₂, weight b (combo α z) = 2^Fintype.card J * (activeOn b z).card := by
  classical
  let c := fun (i : ι) (α : J → F₂) => if b i (combo α z) ≠ 0 then 1 else 0
  have h (i : ι) : 2 * ∑ α, c i α =
      if ∃ j, b i (z j) ≠ 0 then 2^Fintype.card J else 0 := by
    split
    · rename_i h
      obtain ⟨j,hj⟩ := h
      let a : J → F₂ := Pi.single j 1
      have ha : b i (combo a z) = 1 := by
        simpa [combo_apply,a,Pi.single_apply,ite_smul] using
          (binary_cases (b i (z j))).resolve_left hj
      have step (α : J → F₂) : c i α + c i (α+a) = 1 := by
        have eq : combo (α+a) z = combo α z + combo a z := by
          simp [combo_apply,add_smul,sum_add_distrib]
        unfold c
        rw [eq,map_add,ha]
        exact (show ∀ x : F₂, (if x ≠ 0 then 1 else 0 : ℕ) +
          (if x+1 ≠ 0 then 1 else 0) = 1 by decide) _
      have e : ∑ α, c i (α+a) = ∑ α, c i α := Equiv.sum_comp (Equiv.addRight a) (c i)
      rw [two_mul]
      have g := sum_congr (s₁:=univ) rfl (fun α _ => step α)
      rw [sum_add_distrib, e] at g
      simpa [Fintype.card_fun,ZMod.card] using g
    · rename_i h
      push Not at h
      have zero (α : J → F₂) : b i (combo α z) = 0 := by
        simp [combo_apply,map_sum,map_smul,h]
      simp [c,zero]
  have hw (α : J → F₂) : weight b (combo α z) = ∑ i, c i α := by
    simp only [weight,c,sum_boole,Nat.cast_id]
  simp_rw [hw]
  rw [sum_comm,mul_sum]
  simp_rw [h]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

end
end BinaryMM
