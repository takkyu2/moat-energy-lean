module

public import Moat.MimosaCopies

/-! # A directional number operator tested on the complementary channel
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


theorem decompose (h : ∀ u, occ F u = occ B u + occ C u) (ha : 0 < a) (v : Wave X) :
    (a:ℂ) • resolve F ha v + occ B (resolve F ha v) + occ C (resolve F ha v) = v := by
  rw [add_assoc,←h,←denom_apply,solution]

theorem piece (hs : Apart B C) (h : ∀ u, occ F u = occ B u + occ C u) (u : Wave X) :
    ‖occ C u‖^2 ≤ ‖occ F u‖^2 := by
  rw [h,norm_add_sq (𝕜:=ℂ)]
  change _ ≤ _+2*(⟪occ B u,occ C u⟫_ℂ).re+_
  linarith only [hs.cross u,sq_nonneg ‖occ B u‖]

theorem tighter (hs : Apart B C) (h : ∀ u, occ F u = occ B u + occ C u)
    (ha : 0 < a) (v : Wave X) :
    ‖occ C (resolve F ha v)‖^2 ≤ (⟪occ C (resolve F ha v),v⟫_ℂ).re := by
  let u := resolve F ha v
  change ‖occ C u‖^2 ≤ (⟪occ C u,v⟫_ℂ).re
  conv => rhs;rw [←decompose h ha v]
  rw [inner_add_right,inner_add_right,inner_smul_right,Complex.add_re,Complex.add_re,
    Complex.re_ofReal_mul,inner_norm_sq,occ_left,←occ_right,occ_mass]
  linarith only [hs.flip.cross (resolve F ha v),mul_nonneg ha.le
    (mass_nonneg C (resolve F ha v))]

theorem directional (hs : Apart B C) (h : ∀ u, occ F u = occ B u + occ C u)
    (ha : 0 < a) (v : Wave X) :
    localMass B (occ C (resolve F ha v)) ≤ (⟪occ C (resolve F ha v),occ B v⟫_ℂ).re := by
  let u := resolve F ha v
  have he : occ B v = (a:ℂ) • occ B u + occ C (occ B u) + occ B (occ B u) := by
    have hv : (a:ℂ) • u + occ B u + occ C u = v := decompose h ha v
    rw [←hv,map_add,map_add,map_smul,commute hs]
    module
  change localMass B (occ C u) ≤ (⟪occ C u,occ B v⟫_ℂ).re
  rw [he,inner_add_right,inner_add_right,inner_smul_right,Complex.add_re,Complex.add_re,
    Complex.re_ofReal_mul,←commute hs,occ_mass]
  have hh : 0 ≤ (⟪occ C u,occ B (occ B u)⟫_ℂ).re := by
    rw [occ_right,←occ_left,commute hs,occ_left,←occ_right,occ_mass]
    exact mass_nonneg ..
  linarith only [hh,mul_nonneg ha.le (hs.flip.cross u)]

end Mimosa
end Moat
