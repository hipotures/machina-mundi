import BinaryMM.Pairing

/-! A slice has two indexed lists, a common trilinear identity, and
    a matrix on which the first list has the prescribed values. -/
namespace BinaryMM
open Matrix Module Compression Koszul
open scoped Classical
noncomputable section

structure Terms (n : ℕ) (ι : Type) where
  a : ι → Form n
  b : ι → Form n
  c : ι → Form n

variable {n r : ℕ} {ι σ : Type} [Fintype ι] [Fintype σ]

namespace Terms

def eval (z : Terms n ι) (A B X : Mat F₂ n) : F₂ :=
  ∑ j, z.a j A * z.b j B * z.c j X

def swap (z : Terms n ι) : Terms n ι where
  a j := preT (z.a j)
  b := z.c
  c := z.b

theorem swap_eval (z : Terms n ι) (A B X : Mat F₂ n) :
    z.swap.eval A B X = z.eval Aᵀ X B :=
  Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

omit [Fintype ι] in
theorem swap_swap (z : Terms n ι) : z.swap.swap = z := by
  have eq (a : Form n) : preT (preT a) = a := LinearMap.ext fun X => by
    rw [preT_apply,preT_apply,transpose_transpose]
  simp [swap,eq]

def toRestricted (z : Terms n ι) (E : Space n)
    (h : ∀ A B X, B ∈ E → pairing n X (A * B) = z.eval A B X) : Restricted E ι where
  left := z.a
  right j := (z.b j).domRestrict E
  out j := (pairing n).symm (z.c j)
  correct A B := by
    apply pair_ext
    intro X
    rw [h A B.val X B.property,map_sum]
    simp only [map_smul,pair_rep,smul_eq_mul,LinearMap.domRestrict_apply,eval]

end Terms

structure Parts (n : ℕ) (ι σ : Type) [Fintype ι] [Fintype σ] where
  I : Terms n ι
  S : Terms n σ
  pivot : Mat F₂ n
  off : ∀ j, I.a j pivot = 0
  onS : ∀ j, S.a j pivot = 1
  trilinear : ∀ A B X, pairing n X (A * B) = I.eval A B X + S.eval A B X

namespace Parts
variable (f : Parts n ι σ)

def swap : Parts n ι σ where
  I := f.I.swap
  S := f.S.swap
  pivot := f.pivotᵀ
  off j := by rw [Terms.swap,preT_apply,transpose_transpose,f.off]
  onS j := by rw [Terms.swap,preT_apply,transpose_transpose,f.onS]
  trilinear A B X := by
    rw [pair_swap,Terms.swap_eval,Terms.swap_eval,f.trilinear]

def raw := nulls f.S.b
def H := nulls f.I.a
def Y := nulls f.I.c

@[simp] theorem swap_H : f.swap.H = transSpace f.H := nulls_trans f.I.a
@[simp] theorem swap_dim : finrank F₂ f.swap.H = finrank F₂ f.H := by rw [swap_H,trans_dim]
@[simp] theorem swap_swap : f.swap.swap = f := by
  cases f
  simp [swap,Terms.swap_swap]

theorem cut (A B X : Mat F₂ n) (hb : B ∈ f.raw) :
    pairing n X (A * B) = f.I.eval A B X := by
  have he : f.S.eval A B X = 0 := Finset.sum_eq_zero fun j _ => by
    rw [mem_nulls.mp hb j,mul_zero,zero_mul]
  rw [f.trilinear,he,add_zero]

theorem other (A B X : Mat F₂ n) (ha : A ∈ f.H) :
    pairing n X (A * B) = f.S.eval A B X := by
  have he : f.I.eval A B X = 0 := Finset.sum_eq_zero fun j _ => by
    rw [mem_nulls.mp ha j,zero_mul,zero_mul]
  rw [f.trilinear,he,zero_add]

theorem slice (B X : Mat F₂ n) :
    pairing n X (f.pivot * B) = ∑ j, f.S.b j B * f.S.c j X := by
  rw [f.other _ _ _ (mem_nulls.mpr f.off)]
  exact Finset.sum_congr rfl fun j _ => by rw [f.onS j,one_mul]

def restrict (G : Space n) (s : G ≤ f.raw) : Restricted G ι :=
  f.I.toRestricted G (fun A B X h => f.cut A B X (s h))

theorem vanish {A B : Mat F₂ n} (ha : A ∈ f.H) (hb : B ∈ f.raw) : A * B = 0 := by
  apply pair_zero
  intro X
  rw [f.cut A B X hb]
  exact Finset.sum_eq_zero fun j _ => by rw [mem_nulls.mp ha j,zero_mul,zero_mul]

end Parts

namespace Formula

abbrev Inactive (f : Formula F₂ n r) (A : Mat F₂ n) := {i : Fin r // ¬ f.left i A ≠ 0}

def terms (f : Formula F₂ n r) {κ : Type} (j : κ → Fin r) : Terms n κ :=
  ⟨f.left ∘ j,f.right ∘ j,fun i => pairing n (f.out (j i))⟩

def parts (f : Formula F₂ n r) (A₀ : Mat F₂ n) : Parts n (f.Inactive A₀) (f.Active A₀) where
  I := f.terms Subtype.val
  S := f.terms Subtype.val
  pivot := A₀
  off j := not_not.mp j.property
  onS j := (binary_cases _).resolve_left j.property
  trilinear A B X := by
    rw [f.correct,map_sum,← Fintype.sum_subtype_add_sum_subtype (fun i => f.left i A₀ ≠ 0),
      add_comm]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,Terms.eval,terms,Function.comp_apply,pair_comm X]

theorem raw_eq (f : Formula F₂ n r) (A : Mat F₂ n) :
    (f.parts A).raw = LinearMap.ker (f.readB A) := rfl

theorem dual_eq (f : Formula F₂ n r) (A : Mat F₂ n) :
    (f.parts A).swap.raw = (LinearMap.ker (f.emit A).dualMap).comap (pairing n).toLinearMap := by
  ext X
  rw [Submodule.mem_comap,LinearMap.mem_ker,Parts.raw,mem_nulls]
  change (∀ i : f.Active A, pairing n (f.out i.val) X = 0) ↔
    (f.emit A).dualMap (pairing n X) = 0
  have eq (z : f.Active A → F₂) :
      (f.emit A).dualMap (pairing n X) z = ∑ i, z i * pairing n (f.out i.val) X := by
    change pairing n X (f.emit A z) = _
    rw [emit,LinearMap.sum_apply,map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      change pairing n X (z j • f.out j.val) = _
      rw [map_smul,smul_eq_mul,pair_comm]
  constructor
  · intro h
    exact LinearMap.ext fun z => by simp [eq,h]
  · intro h j
    have e := eq (Pi.single j 1)
    rw [h] at e
    simpa [Pi.single_apply,ite_mul] using e.symm

theorem dual_dim (f : Formula F₂ n r) (A : Mat F₂ n) :
    finrank F₂ (f.parts A).swap.raw = finrank F₂ (LinearMap.ker (f.emit A).dualMap) := by
  rw [dual_eq,Submodule.comap_equiv_eq_map_symm]
  exact (Submodule.equivMapOfInjective _ (pairing n).symm.injective _).finrank_eq.symm

end Formula
end
end BinaryMM
