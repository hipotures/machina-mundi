import BinaryMM.JointFinite

/-! Uniform version of the finite estimates. The test width may exceed
    the prescribed support. Enlarging the plane then costs no injectivity loss. -/
namespace BinaryMM.Koszul
open Module Compression
noncomputable section

def Bounds (n d e a u : ℕ) : Prop :=
  u ≤ n ∧ ∀ p l : ℕ, 1 ≤ l → l ≤ p+1 →
    p*d + l*e ≤ l*(a+(2*(p+l).choose p+1)*n) +
      (p+l)*(2*(n*(u-n/(p+1)*l)))

variable {n : ℕ} {ι : Type} [Fintype ι] {E : Space n}

theorem plane_bound (W : Plane n) : finrank F₂ W ≤ n := by
  simpa [Vec] using W.finrank_le

theorem projection_bounds (g : Restricted E ι) (F : Mat F₂ n) (W : Plane n)
    (h : pushed E F ≤ columns W) :
    Bounds n (finrank F₂ (pushed E F)) (finrank F₂ E) (budget g) (finrank F₂ W) := by
  refine ⟨plane_bound W,?_⟩
  intro p l hl hk
  let L := n/(p+1)
  have out : L*(p+1) ≤ n := Nat.div_mul_le_self _ _
  have small := (Nat.mul_le_mul_left L hk).trans out
  obtain ⟨V,hV,dV⟩ := enlarge W (le_max_left _ _) (max_le (plane_bound W) small)
  have incl : pushed E F ≤ columns V := fun _ hA x => hV (h hA x)
  have z := projection_finite g F V incl hl hk ((le_max_right _ _).trans_eq dV.symm) out
  rw [dV,show max (finrank F₂ W) (L*l) - L*l = finrank F₂ W - L*l by omega] at z
  apply z.trans
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _))
    (Nat.mul_le_mul_left _ (by change n*(finrank F₂ W - L*l) ≤ 2*(n*(finrank F₂ W - L*l)); omega))
  have := Nat.mul_le_mul_left ((p+l).choose p) small
  rw [add_mul,one_mul,mul_assoc]
  omega

theorem joint_bounds (g : Restricted E ι) (F : Mat F₂ n) (U V : Plane n)
    (hu : pushed E F ≤ columns U) (hv : killed E F ≤ columns V) :
    Bounds n (finrank F₂ E) (finrank F₂ E) (budget g) (max (finrank F₂ U) (finrank F₂ V)) := by
  have bound := max_le (plane_bound U) (plane_bound V)
  refine ⟨bound,?_⟩
  intro p l hl hk
  let L := n/(p+1)
  let u := max (finrank F₂ U) (finrank F₂ V)
  have out : L*(p+1) ≤ n := Nat.div_mul_le_self _ _
  have small := (Nat.mul_le_mul_left L hk).trans out
  have up : max u (L*l) ≤ n := max_le bound small
  obtain ⟨U',su,du⟩ := enlarge U ((le_max_left _ _).trans (le_max_left _ _)) up
  obtain ⟨V',sv,dv⟩ := enlarge V ((le_max_right _ _).trans (le_max_left _ _)) up
  have hu' : pushed E F ≤ columns U' := fun _ hA x => su (hu hA x)
  have hv' : killed E F ≤ columns V' := fun _ hA x => sv (hv hA x)
  have z := joint_finite g F U' V' hu' hv' hl
    (show L*l ≤ max (finrank F₂ U') (finrank F₂ V') by rw [du,dv,max_self]; exact le_max_right _ _) out
  rw [du,dv,max_self,show max u (L*l) - L*l = u - L*l by omega,add_mul] at z
  apply z.trans
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _)) le_rfl
  have := Nat.mul_le_mul_left ((p+l).choose p) small
  rw [add_mul,one_mul,mul_assoc]
  omega

end
end BinaryMM.Koszul
