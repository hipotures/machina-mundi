import BinaryMM.Either

/-! Direct projection on the row support of the kernel in Section 7.1.
    Its dimension may be strictly less than the width z of the strip. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

namespace Series
variable {k : ℝ} (s : Series k)

theorem direct (E : ∀ n, Space n) (sub : ∀ n, E n ≤ (s.z n).T) :
    (1+s.colE E)*s.path.area E ≤ s.colE E*(k+s.h-s.delta E) := by
  have e := s.path.projected_bound (ι:=fun n => (s.z n).ι) (E:=E)
    (fun n => (s.z n).f.I) (fun n => (s.z n).version _ (sub n)) s.inactive
    (s.path.area_lim (fun n => (s.z n).Y))
  rw [show k+s.h-s.delta E = 1+k+s.y+s.rowE E-2+s.afterE E by unfold delta; ring]
  exact e

theorem fresh (hk : k ≤ 0.556) (hx : s.x ≤ s.r) :
    Fresh s.t s.r (k+s.h-s.flip.t) (k+s.y+(s.p+s.r)/2) s.x := by
  intro small
  have ht := s.positive_t hk
  have hr := s.positive_r hk
  have thin : s.r*s.x < s.t := by
    linarith only [small,mul_pos ht hr,mul_le_mul_of_nonneg_left hx hr.le]
  let E := Route.inner (fun n => (s.z n).T) (fun n => (s.z n).V)
  let d := s.colE E
  let l := k+s.h-s.delta E
  have sub (n) : E n ≤ (s.z n).T := inf_le_left
  have spl : s.t-s.r*s.x ≤ s.path.area E ∧ s.t ≤ s.r*max s.x d :=
    s.path.split (ι:=fun n => (s.z n).J) (E:=fun n => (s.z n).T)
      (W:=fun n => (s.z n).W) (V:=fun n => (s.z n).V)
      (fun n => (s.z n).leftShort) (fun n => (s.z n).clean.strips) s.left_cost
  have td : s.t ≤ s.r*d := by
    rcases le_total s.x d with h|h
    · simpa only [max_eq_right h] using spl.2
    · exact (thin.not_ge (by simpa only [max_eq_left h] using spl.2)).elim
  have pos := pos_of_mul_pos_right (ht.trans_le td) hr.le
  have d1 : d ≤ 1 := s.path.width_le _
  have row : s.rowE E ≤ s.zeta := s.path.rows_sub (fun _ => inf_le_right)
  have hp : s.afterE E ≤ 1-d := s.path.kill_bound (fun n => ((s.z n).version _ (sub n)).projected.kills)
  have cost : l = k+s.y+s.rowE E-1+s.afterE E := by unfold l delta; ring
  have use : s.afterE E * (k+s.h-s.flip.t) ≤
      (1-d)*((k+s.h-s.flip.t)-max 0 (s.flip.t-s.delta E)) := s.reuse E sub
  have uu := s.flip.half
  rw [flip_h] at uu
  have u0 : 0 ≤ s.flip.t := s.flip.path.area_nonneg _
  have m0 : 0 ≤ k+s.h-s.flip.t := by linarith
  refine ⟨d,l,pos,d1,td,?_,?_,?_⟩
  · rw [mul_comm _ (1+d),mul_comm l]
    exact (mul_le_mul_of_nonneg_left spl.1 (by linarith : 0 ≤ 1+d)).trans (s.direct E sub)
  · linarith only [row,s.width_sum,hp,cost]
  · have aux : l-(k+s.h-s.flip.t) ≤ max 0 (s.flip.t-s.delta E) :=
      le_max_of_le_right (by unfold l; linarith)
    have needed : 1-d-s.afterE E ≤ k+s.y+(s.p+s.r)/2-d-s.x-l :=
      by linarith only [row,cost,s.width_sum]
    linarith only [use,mul_le_mul_of_nonneg_right needed m0,
      mul_le_mul_of_nonneg_left aux (sub_nonneg.mpr d1)]

end Series
end
end BinaryMM
