import BinaryMM.KernelWeight

/-! Combine the estimates on a single ultrafilter. Each field of
    Limits is derived from actual restrictions in the two orientations. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

theorem reduction (bad : ¬ Target F₂) :
    ∃ (R k : ℝ) (s : Series k), R ≤ 389/125 ∧ k = R/2-1 ∧
      Limits k s.t s.flip.t s.p s.flip.p s.h s.r s.flip.r s.x s.zeta s.side s.flip.side := by
  obtain ⟨R,k,s,_,hi,hk,dims,ker,sl,supp,hp,hq⟩ := section_four bad
  have small : k ≤ 0.556 := by linarith
  refine ⟨R,k,s,hi,hk,dims,ker,sl,supp,hp,hq,s.projection small _ _,?_,s.kernels,?_,
    s.strips,s.col_strip small,s.row_strip small,s.fresh small s.x_le⟩
  · have e := s.flip.projection small s.flip.c s.flip.γ
    rw [Series.flip_h,Series.flip_flip] at e
    exact e
  · simpa only [Series.flip_flip] using s.flip.kernels

end
end BinaryMM
