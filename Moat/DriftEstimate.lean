module

public import Moat.DriftNear
public import Moat.DriftFar
public import Moat.DriftFixed

/-! # Moving two-body finite part with an arbitrary small continuous change of mass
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
variable {z : Momentum → ℝ}

def average (p : Momentum) (a : ℝ) (z : Momentum → ℝ) :=
  (∫ k in zone, inverseRow p a z k) / (2*π)^2

theorem average_compare (h : Params x p q) (ha : 0 < a) (hz : Change x a q z) :
    |average p a z - Melt.normalized q a| ≤ x^43 + 2*x^23*Melt.normalized q a := by
  obtain ⟨v,hv⟩ := h.roots
  have h₀ := static h.toSmall q a
  have ho := origin h.toSmall h.mem
  have hx := h.pos
  have hf := clip_bound h hz
  have hl i := single_diff h ha hz hv i
  have he : |(∫ k in zone, inverseRow p a z k) - (∫ k in zone, Melt.green q a k)| ≤
      x^43 + 2*x^23*(∫ k in zone, Melt.green q a k) := by
    conv_lhs => rw [←fixed_identity q a,split_row h ha hz,split_row h.base ha h₀,
      split_peaks h ha hz hv,split_peaks h.base ha h₀ ho]
    rw [abs_le] at hf ⊢
    have h₁ := abs_le.mp (hl false)
    have h₂ := abs_le.mp (hl true)
    constructor <;> linarith only [hf,h₁,h₂]
  rw [average,Melt.normalized,←sub_div,abs_div,abs_of_pos (by positivity : 0 < (2*π)^2)]
  refine (div_le_div_of_nonneg_right he (sq_nonneg _)).trans ?_
  rw [add_div,mul_div_assoc]
  exact add_le_add_left (div_le_self (by positivity) (by nlinarith [pi_gt_three])) _

theorem estimate (h : Params x p q) (ha : x^805 ≤ a) (hb : a ≤ x^100)
    (hz : Change x a q z) :
    |average p a z - log (1/a)/(π*J q) - R q| ≤ x^18 := by
  have hx := h.pos
  have hp := (pow_pos hx _).trans_le ha
  have ht := h.toSmall.green h.mem h.lower ha hb
  have hf := h.toSmall.error h.mem h.lower hp hb
  have hh := (average_compare h hp hz).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*x^23)) _)
  have hu : 2*x^23*(1/x^4) = 2*x^19 := by field_simp
  rw [hu,abs_le] at hh
  rw [Melt.reduced,abs_le] at hf
  rw [abs_le]
  have he : x^43 + 2*x^19 + x^96 ≤ x^18 := by
    linarith [h.mono (i := 19) (j := 43),h.mono (i := 19) (j := 96),
      h.drop (i := 18) (j := 19) (C := 4)]
  constructor <;> linarith only [he,hh,hf]

end Drift
end Moat
