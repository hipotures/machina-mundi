import BinaryMM.Whole

/-! The two-sample inequality in Lemma 4. We measure the next increment
    on the space remaining after the current kernel condition. -/
namespace BinaryMM.Compression
open Matrix Module Finset
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ}

abbrev Plane (n : ℕ) := Submodule F₂ (Vec n)
def reach (U : Space n) (x : Vec n) : Plane n := U.map (atVec x)
def step (U : Space n) (x : Vec n) : Space n := U ⊓ LinearMap.ker (atVec x)
def inc (U : Space n) (W : Plane n) (x : Vec n) :=
  finrank F₂ ↥(W ⊔ reach U x) - finrank F₂ W
def good (U : Space n) (W : Plane n) (m : ℕ) :=
  Submodule.span F₂ {x | inc U W x ≤ m}

theorem dim_plane (W : Plane n) : finrank F₂ W ≤ n := by
  simpa only [finrank_pi,Fintype.card_fin] using W.finrank_le

theorem step_dim (U : Space n) (x : Vec n) :
    finrank F₂ (reach U x) + finrank F₂ (step U x) = finrank F₂ U := by
  have r := LinearMap.finrank_range_add_finrank_ker ((atVec x).domRestrict U)
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict] at r
  let L := (LinearMap.ker (atVec x)).comap U.subtype
  have eq : L.map U.subtype = step U x := by
    ext A
    exact ⟨fun ⟨B,hB,e⟩ => e ▸ (show B.val ∈ step U x from ⟨B.property,hB⟩),
      fun h => ⟨⟨A,h.1⟩,h.2,rfl⟩⟩
  have e := (Submodule.equivMapOfInjective U.subtype U.subtype_injective L).finrank_eq
  rw [eq] at e
  rw [← e]
  exact r

theorem inc_dim (U : Space n) (W : Plane n) (x : Vec n) :
    inc U W x + finrank F₂ ↥(W ⊓ reach U x) = finrank F₂ (reach U x) := by
  have le : finrank F₂ W ≤ finrank F₂ ↥(W ⊔ reach U x) := Submodule.finrank_mono le_sup_left
  have e := W.finrank_sup_add_finrank_inf_eq (reach U x)
  unfold inc
  omega

/-- U_{x+y} y lies in Ux ∩ Uy. -/
theorem shift_le (U : Space n) (x y : Vec n) :
    reach (step U (x+y)) y ≤ reach U x ⊓ reach U y := by
  rintro _ ⟨A,hA,rfl⟩
  refine ⟨⟨A,hA.1,?_⟩, A,hA.1,rfl⟩
  have e : A.mulVecLin (x+y) = 0 := hA.2
  rw [map_add] at e
  change A.mulVecLin x = A.mulVecLin y
  apply add_right_cancel (b:=A.mulVecLin y)
  rw [e]; funext i; exact (CharTwo.add_self_eq_zero _).symm

theorem shift_bound (U : Space n) (x y : Vec n) :
    finrank F₂ (reach (step U (x+y)) y) + inc (step U x) (reach U x) y ≤
      finrank F₂ (reach U y) := by
  have h := Submodule.finrank_mono (shift_le U x y)
  have incl : reach (step U x) y ≤ reach U y := Submodule.map_mono inf_le_left
  have le : inc (step U x) (reach U x) y ≤ inc U (reach U x) y :=
    Nat.sub_le_sub_right (Submodule.finrank_mono (sup_le_sup_left incl _)) _
  have dim := inc_dim U (reach U x) y
  omega

abbrev Null (B : Mat F₂ n) := LinearMap.ker B.mulVecLin

def credit (U : Space n) (W : Plane n) (B : Mat F₂ n) : ℝ :=
  𝔼 x : Null B, ((finrank F₂ (reach U x.val) : ℝ) + inc U W x.val)

theorem credit_nn (U : Space n) (W : Plane n) (B : Mat F₂ n) :
    0 ≤ credit U W B := by exact expect_nonneg fun _ _ => by positivity

theorem credit_top (U : Space n) (B : Mat F₂ n) : credit U ⊤ B ≤ n := by
  refine (expect_le_expect (g:=fun _ => (n:ℝ)) ?_).trans_eq (Fintype.expect_const _)
  intro x _
  have he : inc U ⊤ x.val = 0 := by unfold inc; rw [sup_eq_left.mpr le_top, Nat.sub_self]
  rw [he,Nat.cast_zero,add_zero]
  exact_mod_cast dim_plane (reach U x.val)

theorem credit_step (U : Space n) (B : Mat F₂ n) :
    (𝔼 x : Null B, credit (step U x.val) (reach U x.val) B) ≤
      𝔼 x : Null B, (finrank F₂ (reach U x.val) : ℝ) := by
  unfold credit
  rw [expect_comm]
  apply expect_le_expect
  intro y _
  rw [expect_add_distrib]
  have shift : (𝔼 x : Null B, (finrank F₂ (reach (step U (x.val+y.val)) y.val):ℝ)) =
      𝔼 x : Null B, (finrank F₂ (reach (step U x.val) y.val):ℝ) :=
    Fintype.expect_equiv (Equiv.addRight y) _ _ (fun x => rfl)
  rw [← shift,← expect_add_distrib]
  refine (expect_le_expect (g:=fun _ => (finrank F₂ (reach U y.val):ℝ)) ?_).trans_eq
    (Fintype.expect_const _)
  intro x _
  exact_mod_cast shift_bound U x.val y.val

end
end BinaryMM.Compression
