module

public import Moat.MimosaBranch
public import Moat.MimosaSlack

/-! # Directional occupation on the other color from the signed overlap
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

variable {D : J → X → ℂ}


theorem equivalent (hs : Apart B C) (h : ∀ u, occ F u = occ B u + occ C u)
    (hF : Apart D F) (hC : Apart D C) (hB : Apart B D) (hm : Match B D v)
    (he : 0 < e) (ha : 0 < a) (ht : Guard.trace B + Guard.trace D ≤ e^2*a) :
    localMass D (occ C (resolve F ha v)) ≤
    4*a*(⟪occ C (resolve F ha v),occ B (resolve F ha v)⟫_ℂ).re +
      Olive.slack F ha v + e*Valve.charge F a v := by
  let w := occ C (resolve F ha v)
  have hb (u : Wave X) : localMass B u ≤ localMass F u := by
    rw [←occ_mass,←occ_mass,h,inner_add_right,Complex.add_re,occ_mass C]
    exact le_add_of_nonneg_right (mass_nonneg _ _)
  have hm' : localMass B (offset F ha v) ≤ Olive.slack F ha v :=
    (hb _).trans (le_add_of_nonneg_left (mul_nonneg ha.le (sq_nonneg _)))
  have hy : (⟪w,occ D v-occ B v⟫_ℂ).re ≤ e*Valve.charge F a v := by
    apply le_of_mul_le_mul_left _ (mul_pos two_pos he)
    refine (perturbation hB hm he ha ht w).trans ?_
    have hq : a*‖w‖^2 + localMass B v ≤ Valve.charge F a v :=
      add_le_add (mul_le_mul_of_nonneg_left (operator hs h ha v) ha.le) (hb v)
    linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg e),
      mul_nonneg (sq_nonneg e) (charge_nonneg F ha.le v)]
  rw [inner_sub_right,Complex.sub_re] at hy
  unfold w at hy
  linarith only [external hs h hF hC ha v,mixture hs h ha v,hm',hy]

end Mimosa
end Moat
