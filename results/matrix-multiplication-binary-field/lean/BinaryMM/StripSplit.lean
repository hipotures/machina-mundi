import BinaryMM.RangeCost

/-! Apply the joint bound to a strip and its kernel. The second
    compression is valid separately for each orientation. -/
namespace BinaryMM
open Matrix Module Compression Koszul Filter Topology
open scoped Classical
noncomputable section

variable {n : ℕ}

def stripMap (V : Plane n) := (Stable.encode (perp V)).choose

theorem strip_range (V : Plane n) : LinearMap.range (stripMap V).mulVecLin = perp V :=
  (Stable.encode (perp V)).choose_spec

theorem strip_ker (V : Plane n) :
    LinearMap.ker (LinearMap.mulRight F₂ (stripMap V)) = rows V := by
  ext A
  rw [show rows V = rows (perp (perp V)) by rw [perp_perp],rows_perp]
  change A * stripMap V = 0 ↔ _
  constructor
  · intro h x hx
    rw [← strip_range] at hx
    obtain ⟨y,rfl⟩ := hx
    rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,h,zero_mulVec]
  · intro h
    exact kill_mul (show perp V ≤ LinearMap.ker A.mulVecLin from fun _ hx => h _ hx)
      (show stripMap V ∈ columns (perp V) from fun y => strip_range V ▸
        LinearMap.mem_range_self (stripMap V).mulVecLin y)

theorem strip_push {E : Space n} {W V : Plane n} (h : E ≤ columns W ⊔ rows V) :
    pushed E (stripMap V) ≤ columns W := by
  rintro _ ⟨B,hb,rfl⟩ y
  change (B*stripMap V).mulVecLin y ∈ W
  rw [mulVecLin_apply,← mulVec_mulVec]
  have h' := h hb
  rw [show rows V = rows (perp (perp V)) by rw [perp_perp]] at h'
  apply mem_strips.mp h'
  rw [← strip_range]
  exact LinearMap.mem_range_self (stripMap V).mulVecLin y

theorem strip_transpose {E : Space n} {W V : Plane n} (h : E ≤ columns W ⊔ rows V) :
    transSpace E ≤ columns V ⊔ rows W := by
  intro B hb
  obtain ⟨A,ha,C,hc,he⟩ := Submodule.mem_sup.mp (h (trans_mem.mp hb))
  exact Submodule.mem_sup.mpr ⟨Cᵀ,hc,Aᵀ,show Aᵀᵀ ∈ columns W by rwa [transpose_transpose],
    by rw [add_comm,← transpose_add,he,transpose_transpose]⟩

namespace Route
variable (r : Route) {E : ∀ n, Space n} {W V : ∀ n, Plane n}
    {ι : ℕ → Type} [∀ n, Fintype (ι n)] {a : ℝ}

def inner (E : ∀ n, Space n) (V : ∀ n, Plane n) (n : ℕ) := E n ⊓ rows (V n)

theorem split (g : ∀ n, Restricted (E n) (ι n)) (h : ∀ n, E n ≤ columns (W n) ⊔ rows (V n))
    (cost : Tendsto (quad fun n => budget (g n)) r.F (𝓝 a)) :
    r.area E - (a-r.area E)*r.width W ≤ r.area (inner E V) ∧
    r.area E ≤ (a-r.area E)*max (r.width W) (r.cols (inner E V)) := by
  let G := fun n => pushed (E n) (stripMap (V n))
  have vk (n) : killed (E n) (stripMap (V n)) ≤ columns (colSpan (inner E V n)) := by
    rw [killed,strip_ker]
    exact fun _ hx => col_mem hx
  obtain ⟨h1,h2⟩ := Koszul.both (N:=id) (ι:=ι) (G:=E) (W:=W)
    (V:=fun n => colSpan (inner E V n)) g (fun n => stripMap (V n))
    (fun n => strip_push (h n)) vk (tendsto_id.mono_left r.far)
    (r.area_lim G) (r.area_lim E) cost (r.width_lim W) (r.width_lim _)
  have he : r.area G + r.area (inner E V) = r.area E := by
    apply tendsto_nhds_unique ((r.area_lim G).add (r.area_lim _))
    apply (r.area_lim E).congr'
    exact Eventually.of_forall fun n => by
      have e := split_dim (E n) (stripMap (V n))
      rw [killed,strip_ker] at e
      simp only [quad,dimM,← add_div,G,inner,← Nat.cast_add]
      exact congrArg (fun m : ℕ => (m:ℝ)/(n:ℝ)^2) e.symm
  unfold cols
  constructor <;> linarith

end Route
end
end BinaryMM
