import BinaryMM.Block
import BinaryMM.Supports

/-! Exterior multiplication in subset coordinates. In characteristic two
    the boundary of the boundary is zero by pairing the two orders
    of removing distinct indices. -/
namespace BinaryMM.Koszul
open Finset Module LinearMap
noncomputable section

abbrev Face (d p : ℕ) := ↥((range d).powersetCard p)
variable {d p : ℕ}

theorem face_card (d p : ℕ) : Fintype.card (Face d p) = d.choose p := by
  simp [Face,card_powersetCard]

theorem face_sub (S : Face d p) : S.val ⊆ range d := (mem_powersetCard.mp S.property).1
theorem face_size (S : Face d p) : S.val.card = p := (mem_powersetCard.mp S.property).2

def drop (S : Face d (p+1)) (i : ℕ) (h : i ∈ S.val) : Face d p :=
  ⟨S.val.erase i,mem_powersetCard.mpr ⟨(erase_subset _ _).trans (face_sub S),
    by rw [card_erase_of_mem h,face_size]; omega⟩⟩

abbrev Miss (d p a : ℕ) := ↥(((range d).erase a).powersetCard p)

theorem miss_card {a : ℕ} (ha : a < d) (p : ℕ) :
    Fintype.card (Miss d p a) = (d-1).choose p := by
  simp [Miss,card_powersetCard,card_erase_of_mem (mem_range.mpr ha)]

def fill {a : ℕ} (ha : a < d) (S : Miss d p a) : Face d (p+1) :=
  ⟨insert a S.val,by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp S.property
    exact mem_powersetCard.mpr ⟨insert_subset (mem_range.mpr ha)
      (sub.trans (erase_subset _ _)), by
        rw [card_insert_of_notMem (fun m => notMem_erase _ _ (sub m)),sz]⟩⟩

variable {V W : Type} [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]

/-- Array of linear maps in place of scalar coefficients. -/
def action (d p : ℕ) (L : ℕ → V →ₗ[F₂] W) :
    (Face d p → V) →ₗ[F₂] (Face d (p+1) → W) where
  toFun v S := ∑ i ∈ S.val.attach, L i.val (v (drop S i.val i.property))
  map_add' v w := by ext S; simp [sum_add_distrib]
  map_smul' c v := by ext S; simp [Finset.smul_sum]

def readFace {W : Type} [Zero W] (v : Face d p → W) (S : Finset ℕ) : W :=
  if h : S ∈ (range d).powersetCard p then v ⟨S,h⟩ else 0

@[simp] theorem read_val {W : Type} [Zero W] (v : Face d p → W) (S : Face d p) :
    readFace v S.val = v S := by simp [readFace, S.property]

theorem action_apply (L : ℕ → V →ₗ[F₂] W) (v : Face d p → V) (S : Face d (p+1)) :
    action d p L v S = ∑ i ∈ S.val, L i (readFace v (S.val.erase i)) := by
  rw [← sum_attach S.val (fun i => L i (readFace v (S.val.erase i)))]
  exact sum_congr rfl fun i _ => congrArg (L i.val) (read_val v (drop S i.val i.property)).symm

def extMul (u : ℕ → F₂) (w : Finset ℕ → F₂) (S : Finset ℕ) : F₂ :=
  ∑ i ∈ S, u i * w (S.erase i)

theorem twice (u : ℕ → F₂) (w : Finset ℕ → F₂) (S : Finset ℕ) :
    extMul u (extMul u w) S = 0 := by
  unfold extMul
  simp_rw [mul_sum]
  rw [sum_sigma']
  apply sum_involution (fun z _ => ⟨z.snd,z.fst⟩)
  · rintro ⟨i,j⟩ _
    dsimp
    rw [erase_right_comm, mul_left_comm (u j) (u i)]
    exact CharTwo.add_self_eq_zero _
  · intro z hz _ eq
    exact (mem_erase.mp (mem_sigma.mp hz).2).1 (congrArg Sigma.fst eq)
  · intro z _; rfl
  · intro z hz
    obtain ⟨hi,hj⟩ := mem_sigma.mp hz
    exact mem_sigma.mpr ⟨(mem_erase.mp hj).2,mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩⟩

def wedge (d p : ℕ) (u : ℕ → F₂) :=
  action d p (fun i => u i • (LinearMap.id : F₂ →ₗ[F₂] F₂))

theorem wedge_apply (u : ℕ → F₂) (v : Face d p → F₂) (S : Face d (p+1)) :
    wedge d p u v S = extMul u (readFace v) S.val := by
  unfold wedge; rw [action_apply]; rfl

theorem pivot_zero (u : ℕ → F₂) (w : Finset ℕ → F₂) {a : ℕ} (ha : a < d)
    (hu : u a ≠ 0) (h : ∀ T : Miss d p a, extMul u w (fill ha T).val = 0)
    (S : Face d (p+1)) : extMul u w S.val = 0 := by
  have contains (T : Finset ℕ) (ht : T ⊆ range d) (sz : T.card = p+1)
      (mem : a ∈ T) : extMul u w T = 0 := by
    have sub : T.erase a ⊆ (range d).erase a := erase_subset_erase a ht
    let R : Miss d p a := ⟨T.erase a,mem_powersetCard.mpr ⟨sub,by
      rw [card_erase_of_mem mem,sz]; omega⟩⟩
    simpa only [fill,R,insert_erase mem] using h R
  by_cases mem : a ∈ S.val
  · exact contains _ (face_sub S) (face_size S) mem
  have z := twice u w (insert a S.val)
  unfold extMul at z
  rw [sum_insert mem,erase_insert mem] at z
  have tail : ∑ i ∈ S.val, u i * extMul u w ((insert a S.val).erase i) = 0 := by
    apply sum_eq_zero
    intro i hi
    have sub : insert a S.val ⊆ range d := insert_subset (mem_range.mpr ha) (face_sub S)
    rw [contains _ ((erase_subset _ _).trans sub) _ _,mul_zero]
    · rw [card_erase_of_mem (mem_insert_of_mem hi),card_insert_of_notMem mem,face_size]; omega
    · exact mem_erase.mpr ⟨fun e => mem (e.symm ▸ hi),mem_insert_self _ _⟩
  change u a * extMul u w S.val + ∑ i ∈ S.val, u i * extMul u w ((insert a S.val).erase i) = 0 at z
  rw [tail,add_zero] at z
  exact (mul_eq_zero.mp z).resolve_left hu

theorem wedge_rank (d p : ℕ) (u : ℕ → F₂) :
    finrank F₂ (LinearMap.range (wedge d p u)) ≤ (d-1).choose p := by
  by_cases h : ∃ a < d, u a ≠ 0
  · obtain ⟨a,ha,hu⟩ := h
    let R := LinearMap.range (wedge d p u)
    let L : R →ₗ[F₂] (Miss d p a → F₂) :=
      LinearMap.pi fun S => (LinearMap.proj (fill ha S)).comp R.subtype
    have inj : Function.Injective L := by
      rw [← ker_eq_bot,ker_eq_bot']
      rintro ⟨_,v,rfl⟩ hz
      apply Subtype.ext
      funext S
      rw [show (⟨wedge d p u v,mem_range_self _ v⟩ : R).val = wedge d p u v from rfl,
        wedge_apply]
      apply pivot_zero _ _ ha hu _ S
      intro T
      rw [← wedge_apply]
      exact congrFun hz T
    simpa only [finrank_pi,miss_card ha] using finrank_le_finrank_of_injective inj
  · push Not at h
    have he : wedge d p u = 0 := by
      apply LinearMap.ext; intro v; funext S
      rw [wedge_apply]
      exact sum_eq_zero fun i hi => by rw [h i (mem_range.mp (face_sub S hi)),zero_mul]
    rw [he,LinearMap.range_zero]; simp

end
end BinaryMM.Koszul
