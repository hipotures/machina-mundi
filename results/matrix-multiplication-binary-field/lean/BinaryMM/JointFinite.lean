import BinaryMM.Tests

/-! Explicit bounds at finite n for the projection and joint estimate.
    Here p = k - 1, l = ℓ and L is the number of copies of the block. -/
namespace BinaryMM.Koszul
open Matrix Module Finset Compression
open scoped Classical
noncomputable section

variable {n p l L : ℕ} {ι : Type} [Fintype ι] {E : Space n}

def budget (g : Restricted E ι) := Fintype.card ι - listRank g.left

private theorem scale {a b c d : ℕ} (hl : 1 ≤ l)
    (h : (p+l).choose p * a + (p+l-1).choose p * b ≤
         (p+l-1).choose p * c + (p+l).choose p * d) :
    (p+l) * a + l * b ≤ l * c + (p+l) * d := by
  have he := Nat.choose_mul_succ_eq (p+l-1) p
  rw [show p+l-1+1 = p+l by omega,show p+l-p = l by omega] at he
  rw [mul_comm _ (p+l),mul_comm _ l] at he
  have e := Nat.mul_le_mul_left l h
  rw [mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,← he] at e
  apply Nat.le_of_mul_le_mul_left (c := (p+l-1).choose p) _ (Nat.choose_pos (by omega))
  convert e using 1 <;> ring

private theorem active_cost (g : Restricted E ι) {d e : ℕ} (B : Fin d → Mat F₂ n)
    (sz : (activeOn g.left B).card + listRank g.left ≤ Fintype.card ι + e) :
    (activeOn g.left B).card ≤ budget g + e := by unfold budget; omega

theorem projection_finite (g : Restricted E ι) (F : Mat F₂ n) (W : Plane n)
    (h : pushed E F ≤ columns W) (hl : 1 ≤ l) (hk : l ≤ p+1)
    (hin : L*l ≤ finrank F₂ W) (hout : L*(p+1) ≤ n) :
    p * finrank F₂ (pushed E F) + l * finrank F₂ E ≤
    l * (budget g + ((p+l).choose p * (L*l) + n)) + (p+l) * (n * (finrank F₂ W - L*l)) := by
  obtain ⟨B,a,f,inc,hf,ha,sz⟩ := with_pivot g.left W hl hk hin hout
  have h₁ := column_bound h inc hf
  rw [grid_dim,mul_comm (n*_)] at h₁
  have h₂ := pivot_bound (killed E F) p B a ha
  have h₃ := (joint_bound g p B F).trans (Nat.mul_le_mul_right _ (active_cost g B sz))
  rw [mul_comm (budget g + _)] at h₃
  have z := scale (p := p) (a := finrank F₂ (pushed E F)) (b := finrank F₂ (killed E F))
    (c := budget g + ((p+l).choose p * (L*l) + n)) (d := n * (finrank F₂ W - L*l))
    hl (by omega)
  rw [← split_dim E F, mul_add l,← add_assoc,← add_mul]
  exact z

theorem joint_finite (g : Restricted E ι) (F : Mat F₂ n) (U V : Plane n)
    (hu : pushed E F ≤ columns U) (hv : killed E F ≤ columns V)
    (hl : 1 ≤ l) (hin : L*l ≤ max (finrank F₂ U) (finrank F₂ V)) (hout : L*(p+1) ≤ n) :
    (p+l) * finrank F₂ E ≤ l * (budget g + 2 * ((p+l).choose p * (L*l))) +
    (p+l) * (2 * (n * (max (finrank F₂ U) (finrank F₂ V) - L*l))) := by
  let u := max (finrank F₂ U) (finrank F₂ V)
  have bound : u ≤ n := by
    have hu := U.finrank_le
    have hv := V.finrank_le
    rw [finrank_pi,Fintype.card_fin] at hu hv
    exact max_le hu hv
  obtain ⟨U',su,du⟩ := enlarge U (le_max_left _ _) bound
  obtain ⟨V',sv,dv⟩ := enlarge V (le_max_right _ _) bound
  obtain ⟨B,f,f',inc,inc',hf,hf',sz⟩ := with_planes g.left U' V'
    (hin.trans_eq du.symm) (hin.trans_eq dv.symm) hout
  have h₁ := column_bound (show pushed E F ≤ columns U' from fun _ hm v => su (hu hm v)) inc hf
  have h₂ := column_bound (show killed E F ≤ columns V' from fun _ hm v => sv (hv hm v)) inc' hf'
  rw [grid_dim,du,mul_comm (n*_)] at h₁
  rw [grid_dim,dv,mul_comm (n*_)] at h₂
  have h₃ := (joint_bound g p B F).trans (Nat.mul_le_mul_right _ (active_cost g B sz))
  rw [mul_comm (budget g + _)] at h₃
  have z := scale (p := p) (a := finrank F₂ E) (b := 0)
    (c := budget g + 2 * ((p+l).choose p * (L*l))) (d := 2 * (n * (u - L*l))) hl (by
      rw [← split_dim E F,mul_add,mul_zero,add_zero,two_mul (n*_),mul_add _ (n*_)]
      unfold u
      omega)
  simpa only [mul_zero,add_zero] using z

end
end BinaryMM.Koszul
