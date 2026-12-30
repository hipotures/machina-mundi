import BinaryMM.Exterior

/-! The exterior power operator of Lemma 5. An active summand factors
    through exterior multiplication by one vector. -/
namespace BinaryMM.Koszul
open Matrix Module Finset
open scoped Classical
noncomputable section

variable {V W Y : Type} [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
    [AddCommGroup Y] [Module F₂ Y] {ι : Type} {d n p : ℕ}

def liftMap (ι : Type) (f : V →ₗ[F₂] W) : (ι → V) →ₗ[F₂] (ι → W) :=
  LinearMap.pi fun i => f.comp (LinearMap.proj i)

@[simp] theorem lift_apply (f : V →ₗ[F₂] W) (v : ι → V) (i : ι) :
    liftMap ι f v i = f (v i) := rfl

theorem lift_read (f : V →ₗ[F₂] W) (v : Face d p → V) (S : Finset ℕ) :
    readFace (liftMap _ f v) S = f (readFace v S) := by
  unfold readFace
  split
  · rfl
  · exact (map_zero f).symm

theorem comp_left [FiniteDimensional F₂ W] (F : V →ₗ[F₂] W) (G : W →ₗ[F₂] Y) :
    finrank F₂ (LinearMap.range (G.comp F)) ≤ finrank F₂ (LinearMap.range F) := by
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

theorem comp_right [FiniteDimensional F₂ Y] (F : V →ₗ[F₂] W) (G : W →ₗ[F₂] Y) :
    finrank F₂ (LinearMap.range (G.comp F)) ≤ finrank F₂ (LinearMap.range G) :=
  Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

theorem sum_rank [FiniteDimensional F₂ W] (s : Finset ι) (F : ι → V →ₗ[F₂] W)
    {c : ℕ} (h : ∀ i, finrank F₂ (LinearMap.range (F i)) ≤ c) :
    finrank F₂ (LinearMap.range (∑ i ∈ s, F i)) ≤ s.card*c := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,LinearMap.range_zero]; simp
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul,add_comm (s.card*c)]
    exact ((Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)).trans (Nat.add_le_add (h i) ih)

def pad {W : Type} [Zero W] (Z : Fin d → W) (j : ℕ) : W :=
  if h : j < d then Z ⟨j,h⟩ else 0

def flatten (p : ℕ) (E : Space n) (Z : Fin d → Mat F₂ n) :=
  action d p (fun i => (LinearMap.mulLeft F₂ (pad Z i)).domRestrict E)

theorem flatten_apply (E : Space n) (Z : Fin d → Mat F₂ n)
    (v : Face d p → E) (S : Face d (p+1)) :
    flatten p E Z v S = ∑ i ∈ S.val, pad Z i * (readFace v (S.val.erase i)).val := by
  unfold flatten
  rw [action_apply]
  rfl

variable {E : Space n} [Fintype ι] (g : Restricted E ι) (Z : Fin d → Mat F₂ n)

def term (p : ℕ) (i : ι) :=
  (liftMap (Face d (p+1)) (LinearMap.toSpanSingleton F₂ _ (g.out i))).comp
    ((wedge d p (fun j => g.left i (pad Z j))).comp (liftMap _ (g.right i)))

theorem term_rank (i : ι) :
    finrank F₂ (LinearMap.range (term g Z p i)) ≤ (d-1).choose p := by
  unfold term
  exact (comp_left _ _).trans ((comp_right _ _).trans (wedge_rank _ _ _))

theorem term_apply (i : ι) (v : Face d p → E) (S : Face d (p+1)) :
    term g Z p i v S = ∑ j ∈ S.val,
      (g.left i (pad Z j) * g.right i (readFace v (S.val.erase j))) • g.out i := by
  simp only [term,LinearMap.comp_apply,lift_apply,wedge_apply,extMul,lift_read,
    LinearMap.toSpanSingleton_apply,Finset.sum_smul]

theorem inactive (i : ι) (hi : i ∉ activeOn g.left Z) : term g Z p i = 0 := by
  have zero (j : ℕ) : g.left i (pad Z j) = 0 := by
    unfold pad
    split
    · rename_i h
      by_contra ne
      unfold activeOn at hi
      simp only [mem_filter] at hi
      exact hi ⟨mem_univ _,⟨⟨j,h⟩,ne⟩⟩
    · exact map_zero _
  apply LinearMap.ext
  intro v
  funext S
  simp only [term_apply,zero,zero_mul,zero_smul,sum_const_zero]
  rfl

theorem flatten_sum (p : ℕ) :
    flatten p E Z = ∑ i ∈ activeOn g.left Z, term g Z p i := by
  rw [sum_subset (subset_univ _) (fun i _ h => inactive g Z i h)]
  apply LinearMap.ext
  intro v
  funext S
  rw [flatten_apply,LinearMap.sum_apply,Finset.sum_apply]
  simp_rw [g.correct,term_apply]
  exact sum_comm

theorem flatten_bound (p : ℕ) :
    finrank F₂ (LinearMap.range (flatten p E Z)) ≤
      (activeOn g.left Z).card * (d-1).choose p := by
  rw [flatten_sum g]
  exact sum_rank _ _ (term_rank g Z)

end
end BinaryMM.Koszul
