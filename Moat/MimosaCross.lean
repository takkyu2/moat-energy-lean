module

public import Moat.MimosaAxes

/-! # Perturb the positive mixed occupation without losing a square root
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mimosa
open Moat.LocalTest Moat.Guard Moat.Dual Moat.Valve Moat.Sorrel
variable {X I J K : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K]
    {F G : I → X → ℂ} {B : J → X → ℂ} {C : K → X → ℂ} {a b e : ℝ}
    {v w : Wave X}
set_option maxHeartbeats 800000


def mixCost (B : J → X → ℂ) (C : K → X → ℂ) (v : Wave X) :=
  (⟪occ C v,occ B v⟫_ℂ).re

theorem mix_bound (h : ∀ u, occ F u = occ B u + occ C u)
    (v : Wave X) :
    2*mixCost B C v ≤ ‖occ F v‖^2 := by
  rw [h,add_comm,norm_add_sq (𝕜:=ℂ)]
  change 2*mixCost B C v ≤ _ + 2*mixCost B C v + _
  linarith only [sq_nonneg ‖occ B v‖,sq_nonneg ‖occ C v‖]

theorem mix_near (hs : Apart B C) (h : ∀ u, occ F u = occ B u + occ C u)
    (v w : Wave X) :
    mixCost B C v ≤ 2*mixCost B C w + ‖occ F (v-w)‖^2 := by
  let u := v-w
  have hx : 0 ≤ mixCost B C (w-u) := hs.flip.cross _
  have he : mixCost B C (w+u)+mixCost B C (w-u) =
      2*mixCost B C w + 2*mixCost B C u := by
    simp only [mixCost,map_add,map_sub,inner_add_left,inner_sub_left,inner_add_right,
      inner_sub_right,Complex.add_re,Complex.sub_re]
    ring
  rw [show w+u=v by unfold u;abel] at he
  have hh := mix_bound h u
  change _ ≤ _ + ‖occ F u‖^2
  linarith only [hh,he,hx]

end Mimosa
end Moat
