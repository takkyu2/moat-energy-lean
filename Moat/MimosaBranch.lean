module

public import Moat.MimosaAxes

/-! # A complementary gate remains small on a separate copy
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

theorem external (hs : Apart B C) (h : ∀ u, occ F u = occ B u + occ C u)
    (hF : Apart D F) (hC : Apart D C) (ha : 0 < a) (v : Wave X) :
    localMass D (occ C (resolve F ha v)) ≤ (⟪occ C (resolve F ha v),occ D v⟫_ℂ).re := by
  rw [occ_right,Complex.re_sum]
  refine sum_le_sum fun j _ => ?_
  rw [hC.flip.lower,resolve_comm F _ ha (hF j)]
  exact tighter hs h ha _

theorem operator (hs : Apart B C) (h : ∀ u, occ F u = occ B u + occ C u)
    (ha : 0 < a) (v : Wave X) :
    ‖occ C (resolve F ha v)‖^2 ≤ ‖v‖^2 := by
  have he := (tighter hs h ha v).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm ..))
  linarith only [he,sq_nonneg (‖occ C (resolve F ha v)‖-‖v‖)]

theorem absorb (B : J → X → ℂ) (v w : Wave X) :
    2*(⟪v,occ B w⟫_ℂ).re ≤ localMass B v + localMass B w := by
  rw [occ_right,Complex.re_sum,localMass,localMass,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hh := sq_nonneg ‖lower (B j) v-lower (B j) w‖
  rw [norm_sub_sq (𝕜:=ℂ)] at hh
  change 0 ≤ _-2*(⟪lower (B j) v,lower (B j) w⟫_ℂ).re+_ at hh
  linarith only [hh]

theorem mixture (hs : Apart B C) (h : ∀ u, occ F u = occ B u + occ C u)
    (ha : 0 < a) (v : Wave X) :
    (⟪occ C (resolve F ha v),occ B v⟫_ℂ).re ≤
    4*a*(⟪occ C (resolve F ha v),occ B (resolve F ha v)⟫_ℂ).re +
      localMass B (offset F ha v) := by
  have hh := absorb B (occ C (resolve F ha v)) (offset F ha v)
  conv at hh => lhs;rw [offset,map_sub,map_smul,inner_sub_right,
    inner_smul_right,Complex.sub_re,Complex.re_ofReal_mul]
  linarith only [hh,directional hs h ha v]

end Mimosa
end Moat
