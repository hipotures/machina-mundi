import BinaryMM.Route

/-! The two orientations of a sequence of slices. All limiting
    quantities are defined from the actual lists and chosen spaces. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

structure Frame (n : ℕ) where
  ι : Type
  σ : Type
  [fi : Fintype ι]
  [fs : Fintype σ]
  f : Parts n ι σ

attribute [instance] Frame.fi Frame.fs

namespace Frame
variable {n : ℕ} (a : Frame n)

def flip : Frame n := ⟨a.ι,a.σ,a.f.swap⟩
def clean := Stable.clean a.f.raw
abbrev T := a.clean.G
abbrev P := colSpan a.T
abbrev U := rowSpan a.T
abbrev H := a.f.H
abbrev Y := a.f.Y
abbrev W := a.clean.W
abbrev V := a.clean.V
abbrev sub := a.clean.sub
def model (n : ℕ) : Frame n :=
  ⟨(chosen n).Inactive (slice n), (chosen n).Active (slice n), (chosen n).parts (slice n)⟩

theorem flip_involutive : a.flip.flip = a := by
  exact congrArg (fun z : Parts n a.ι a.σ => (⟨a.ι,a.σ,z⟩ : Frame n)) a.f.swap_swap

theorem model_count (n : ℕ) :
    Fintype.card (model n).ι + Fintype.card (model n).σ = rank F₂ n := by
  let f := chosen n
  let A := slice n
  have le : Fintype.card (f.Active A) ≤ rank F₂ n := by
    simp [Formula.Active]
  change Fintype.card (f.Inactive A) + Fintype.card (f.Active A) = _
  unfold Formula.Inactive
  rw [Fintype.card_subtype_compl,Fintype.card_fin]
  exact Nat.sub_add_cancel le

theorem model_bound (n : ℕ) :
    2*n^2 ≤ Fintype.card (model n).σ + finrank F₂ (model n).f.raw +
      finrank F₂ (model n).flip.f.raw + n*(model n).f.pivot.rank := by
  have h := (chosen n).slice_bound (slice n)
  rw [← Formula.dual_dim] at h
  exact h

end Frame

structure Series (k : ℝ) where
  path : Route
  z : ∀ n, Frame n
  inactive : Tendsto (quad fun n => Fintype.card (z n).ι) path.F (𝓝 (1+k))
  active : Tendsto (quad fun n => Fintype.card (z n).σ) path.F (𝓝 (1+k))
  small : Tendsto (lin fun n => (z n).f.pivot.rank) path.F (𝓝 0)
  sylvester : ∀ n, 2*n^2 ≤ Fintype.card (z n).σ + finrank F₂ (z n).f.raw +
    finrank F₂ (z n).flip.f.raw + n*(z n).f.pivot.rank

namespace Series
variable {k : ℝ} (s : Series k)

def flip : Series k where
  path := s.path
  z n := (s.z n).flip
  inactive := s.inactive
  active := s.active
  small := s.small.congr' (Eventually.of_forall fun n => by
    change _ = ((s.z n).f.pivotᵀ.rank:ℝ)/n
    rw [rank_transpose]; rfl)
  sylvester n := by
    rw [Frame.flip_involutive,show (s.z n).flip.f.pivot = (s.z n).f.pivotᵀ from rfl,
      rank_transpose]
    have h := s.sylvester n
    change 2*n^2 ≤ Fintype.card (s.z n).σ + _ + _ + _ at *
    omega

@[simp] theorem flip_flip : s.flip.flip = s := by
  cases s
  simp [flip,Frame.flip_involutive]

def t := s.path.area (fun n => (s.z n).T)
def h := s.path.area (fun n => (s.z n).H)
def y := s.path.area (fun n => (s.z n).Y)
def p := s.path.width (fun n => (s.z n).P)
def a := s.path.width (fun n => (s.z n).U)
def x := s.path.width (fun n => (s.z n).W)
def zeta := s.path.width (fun n => (s.z n).V)

@[simp] theorem flip_h : s.flip.h = s.h := by
  apply tendsto_nhds_unique (s.flip.path.area_lim (fun n => (s.flip.z n).H))
  refine (s.path.area_lim (fun n => (s.z n).H)).congr' (Eventually.of_forall fun n => ?_)
  change _ = (finrank F₂ (s.z n).f.swap.H:ℝ)/(n:ℝ)^2
  rw [Parts.swap_dim]; rfl

theorem raw_lim :
    Tendsto (quad (dimM fun n => (s.z n).f.raw)) s.path.F (𝓝 s.t) := by
  have lim := s.path.area_lim (fun n => (s.z n).f.raw)
  rw [s.path.clean_dim _ (fun n => (s.z n).clean)] at lim
  exact lim

theorem slice_bound : 1 ≤ k+s.t+s.flip.t := by
  have lim := ((s.active.add s.raw_lim).add s.flip.raw_lim).add s.small
  have bound : 2 ≤ 1+k+s.t+s.flip.t+0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    filter_upwards [s.path.large] with n hn
    have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
    simp only [quad,lin,dimM]
    field_simp
    exact_mod_cast s.sylvester n
  linarith

theorem of_ratio {N : ℕ → ℕ} {R : ℝ} (grows : Tendsto N atTop atTop)
    (conv : Tendsto (fun i => ratio (N i)) atTop (𝓝 R)) :
    Nonempty (Series (R/2-1)) := by
  let r : Route := ⟨Ultrafilter.of (Filter.map N atTop), Ultrafilter.of_le _ |>.trans grows⟩
  have realize {g : ℕ → ℝ} {a : ℝ} (h : Tendsto (fun i => g (N i)) atTop (𝓝 a)) :
      Tendsto g r.F (𝓝 a) :=
    (tendsto_map'_iff.mpr h).mono_left (Ultrafilter.of_le _)
  let k := R/2-1
  have onlim : Tendsto (quad fun n => Fintype.card (Frame.model n).σ) r.F (𝓝 (1+k)) := by
    rw [show 1+k = R/2 by unfold k; ring]
    exact realize (balanced_limit grows conv)
  have offlim : Tendsto (quad fun n => Fintype.card (Frame.model n).ι) r.F (𝓝 (1+k)) := by
    have h := (realize (g:=ratio) conv).sub onlim
    rw [show R-(1+k) = 1+k by unfold k; ring] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change (rank F₂ n:ℝ)/(n:ℝ)^2 - _ = _
    simp only [quad,← sub_div]
    rw [← Frame.model_count n,Nat.cast_add,add_sub_cancel_right]
  exact ⟨⟨r,Frame.model,offlim,onlim,small_slice.mono_left r.far,Frame.model_bound⟩⟩

/-- The input for the Section 4 estimates actually exists if the rank
    target fails. We take the orientation only after fixing the limit. -/
theorem of_failure (bad : ¬ Target F₂) :
    ∃ (R k : ℝ) (s : Series k), 3 ≤ R ∧ R ≤ 389/125 ∧ k = R/2-1 ∧ s.flip.t ≤ s.t := by
  obtain ⟨N,R,t,u,hr,e,_,_,_⟩ := limit_of_failure bad
  let k := R/2-1
  obtain ⟨s⟩ := of_ratio e.grows e.coeff
  rcases le_total s.flip.t s.t with h|h
  · exact ⟨R,k,s,e.three,hr,rfl,h⟩
  · exact ⟨R,k,s.flip,e.three,hr,rfl,by rw [flip_flip]; exact h⟩

end Series
end
end BinaryMM
