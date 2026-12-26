module

public import Moat.DriftPair
public import Moat.DriftClose

/-! # Two compact disjoint translates capture the entire low sublevel
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Drift

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
open LZ.Mid
variable {x a b r t : ℝ} {p q k : Momentum}
set_option exponentiation.threshold 5000
variable {v : Bool → Momentum} {d : Bool}

def box (x : ℝ) (q : Momentum) (v : Bool → Momentum) (d : Bool) :=
  Metric.closedBall (center q d + v d) (x^50)

theorem box_mem :
    k ∈ box x q v d ↔ ‖k - (center q d + v d)‖ ≤ x^50 := by
  rw [box,Metric.mem_closedBall,dist_eq_norm]

theorem base_mem : k ∈ box x q 0 d ↔ ‖k - center q d‖ ≤ x^50 := by simp [box_mem]

theorem box_close (h : Small x) (hv : Roots x p q v) (hk : k ∈ box x q v d) :
    ‖k - center q d‖ ≤ 2*x^50 := by
  have he := norm_sub_le_norm_sub_add_norm_sub k (center q d+v d) (center q d)
  rw [add_sub_cancel_left] at he
  linarith [box_mem.mp hk,(hv.size d).trans (h.mono (i := 50) (by decide))]

theorem box_zone (h : Params x p q) (hv : Roots x p q v) (d : Bool) : box x q v d ⊆ zone := by
  intro k hk
  have hu : 2*x^50 ≤ x := by simpa using h.drop (C := 2) (i := 1) (j := 50)
  have hb := (box_close h.toSmall hv hk).trans (hu.trans h.one)
  have h₁ := (dx_le _).trans hb
  have h₂ := (dy_le _).trans hb
  simp only [Prod.fst_sub,Prod.snd_sub,abs_le] at h₁ h₂
  obtain ⟨hi,hj⟩ := center_angle h.mem d
  rw [abs_le] at hi hj
  have := pi_gt_three
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem box_disjoint (h : Params x p q) (hv : Roots x p q v) :
    Disjoint (box x q v false) (box x q v true) := by
  apply Set.disjoint_left.mpr
  intro k hk hl
  have he := (center_distance q).trans (norm_sub_le_norm_sub_add_norm_sub _ k _)
  rw [norm_sub_rev (center q false)] at he
  have hu : 8*x^50 ≤ x := by simpa using h.drop (C := 8) (i := 1) (j := 50)
  linarith [h.lower,h.pos,box_close h.toSmall hv hk,box_close h.toSmall hv hl]

theorem cover (h : Params x p q) (hv : Roots x p q v) (hk : k ∈ zone)
    (hb : radius q k ≤ 2*x^64) :
    k ∈ box x q v false ∪ box x q v true := by
  obtain ⟨d,hd⟩ := near_center h.toSmall h.mem h.lower hk hb
  have hh : k ∈ box x q v d := by
    rw [box_mem,←sub_sub]
    refine (norm_sub_le _ _).trans ?_
    linarith [(hv.size d).trans (h.mono (i := 55) (by decide)),
      h.drop (C := 2) (i := 50) (j := 55)]
  cases d
  · exact Or.inl hh
  · exact Or.inr hh

end Drift
end Moat
