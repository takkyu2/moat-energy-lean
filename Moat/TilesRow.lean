module

public import Moat.TilesCompare

/-! # The massive row on a fine torus, compared with its exact finite part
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

def row (L : ℕ) [NeZero L] (p : Momentum) (a : ℝ) (z : Momentum → ℝ) :=
  (∑ K : Site L, inverseRow p a z (land K)) / Moat.volume L

theorem volume_bound (h : Params x p q) (ha : x^805 ≤ a) (hb : a ≤ x^100)
    (hz : Change x a q z) : Drift.average p a z ≤ 4/x^4 := by
  have hx := h.pos
  have hh := le_of_abs_le (average_compare h ((pow_pos hx _).trans_le ha) hz)
  have he := h.toSmall.green h.mem h.lower ha hb
  have ht : 2*x^23*Melt.normalized q a ≤ 2*(1/x^4) :=
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*x^23)).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le_two (h.cap _)) (by positivity))
  have hr : x^43 ≤ 1/x^4 := (h.cap _).trans (one_le_div (by positivity) |>.mpr (h.cap _))
  rw [show (4:ℝ)/x^4 = 4*(1/x^4) by ring]
  linarith

theorem row_error (h : Params x p q) (hs : Atlas.step L ≤ x^840)
    (ha : x^805 ≤ a) (hb : a ≤ x^100) (hz : Change x a q z) (hl : Slow x z) :
    |row L p a z - Drift.average p a z| ≤ x^18 := by
  have hx := h.pos
  have hi := (inverse_cont h ((pow_pos hx _).trans_le ha) hz).integrableOn_compact
    (μ := 𝕍) zone_compact
  refine (relative (f := fun K : Site L => inverseRow p a z (land K)) hi
    (fun _ _ hk => compare_cell h hs hk ha hz hl)).trans ?_
  refine (mul_le_mul_of_nonneg_left (volume_bound h ha hb hz)
    (by positivity : 0 ≤ x^23)).trans ?_
  rw [show x^23*(4/x^4) = 4*x^19 by field_simp]
  exact h.drop

theorem row_bound (h : Params x p q) (hs : Atlas.step L ≤ x^840)
    (ha : x^805 ≤ a) (hb : a ≤ x^100) (hz : Change x a q z) (hl : Slow x z) :
    |row L p a z - (log (1/a)/(π*J q) + R q)| ≤ x^17 := by
  have he := abs_le.mp (estimate h ha hb hz)
  have h₁ := abs_le.mp (row_error h hs ha hb hz hl)
  rw [abs_le]
  constructor <;> linarith only [he,h₁,h.drop (i := 17) (j := 18) (C := 2)]

end Tiles
end Moat
