module

public import Moat.TilesStep
public import Moat.TilesMass
public import Moat.TilesSquare

/-! # Uniform relative quadrature on the narrowest retained cells
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tiles

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
open LZ.Mid Atlas Shear
variable {x a b r t : ℝ} {p q k : Momentum}
set_option exponentiation.threshold 5000
variable {L : ℕ} [NeZero L] {P K : Site L}
local notation "𝑽" => Moat.volume L
open Drift
variable {z : Momentum → ℝ} {w : ℝ}

theorem displacement (h : Small x) (hs : Atlas.step L ≤ x^840) (hk : k ∈ tile K)
    (p : Momentum) (ha : x^805 ≤ a) : |radius p (land K) - radius p k| ≤ x^30*a := by
  have hx := h.pos
  have hl := length_diff (g (land K)) (g (Q-p-land K)) (g k) (g (Q-p-k))
  have he := g_lipschitz (Q-p-land K) (Q-p-k)
  rw [show Q-p-land K-(Q-p-k) = k-land K by abel,norm_sub_rev] at he
  refine hl.trans ((add_le_add (g_lipschitz _ _) he).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (pow_nonneg hx.le 30))
  rw [←pow_add]
  change _ ≤ x^835
  linarith [land_close hk,h.drop (C := 8) (i := 835) (j := 840)]

theorem slow_diff (h : Small x) (hs : Atlas.step L ≤ x^840) (hk : k ∈ tile K)
    (ha : x^805 ≤ a) (hz : Slow x z) : |z (land K) - z k| ≤ x^28*a^2 := by
  have hx := h.pos
  refine (hz _ _).trans ((mul_le_mul_of_nonneg_left
    ((land_close hk).trans (mul_le_mul_of_nonneg_left hs zero_le_two))
      (by positivity : 0 ≤ 32*x^1590)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg hx.le _) ha 2) (pow_nonneg hx.le 28))
  rw [show 32*x^1590*(2*x^840) = 64*x^2430 by ring,←pow_mul,←pow_add]
  exact h.drop

theorem compare_cell (h : Params x p q) (hs : Atlas.step L ≤ x^840) (hk : k ∈ tile K)
    (ha : x^805 ≤ a) (hz : Change x a q z) (hl : Slow x z) :
    |inverseRow p a z (land K) - inverseRow p a z k| ≤ x^23*inverseRow p a z k := by
  have hx := h.pos
  have hp := (pow_pos hx _).trans_le ha
  have h₀ := radial_sq h.toSmall hp (radius_nonneg _ _) (radius_nonneg _ _)
    (displacement h.toSmall hs hk p ha)
  have h₁ := slow_diff h.toSmall hs hk ha hl
  have hm := lower h hz (tile_zone K hk)
  have ht := positive h hp hz (tile_zone K hk)
  apply inverse h.toSmall ht
  rw [show Drift.denom p a z (land K) - Drift.denom p a z k =
      ((radius p (land K))^2 - (radius p k)^2) + (z (land K) - z k) by
    simp only [Drift.denom,radius_sq,h₂];ring]
  refine (abs_add_le _ _).trans ((add_le_add h₀ h₁).trans ?_)
  have hu : (radius p k)^2 + a^2 + a^2 ≤ 4 * Drift.denom p a z k := by
    linarith [sq_nonneg (radius p k)]
  refine (le_trans ?_ (mul_le_mul_of_nonneg_right (h.drop
    (i := 24) (j := 28) (C := 4)) ht.le))
  linarith only [mul_le_mul_of_nonneg_left hu (pow_nonneg hx.le 28)]

end Tiles
end Moat
