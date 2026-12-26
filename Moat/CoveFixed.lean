module

public import Moat.CoveDen
public import Moat.CoveRotate

/-! # Reduction to a bare, clipped offset sum with an exact common leg
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cove
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ribbon Moat.Tiles
open Moat.Fiber Moat.Offset Moat.Drift
variable {L : ℕ} [NeZero L] {v P ζ j k l : Site L} {o i : Bool}
    {x p w n e r t a b ε θ H α B σ : ℝ}
local notation "𝑉" => volume L
local notation "𝑶" => Loam.cut p w
local notation "𝑺" => Duet.tip L
local notation "𝒖" => other v j
local notation "𝑮" => PairLog.sumSq (other v j) (ζ+j) v
set_option exponentiation.threshold 5000

open Moat.Balsa
local notation "𝑹" => spin L o i
local notation "𝑾" => Cress.weight p w

def denom (w : ℝ) (j v : Site L) :=
  radialIndex w v ^ 2 + radialIndex w (other v j) ^ 2 + radialIndex w (𝑺+j) ^ 2

def fixed (p w : ℝ) (j v : Site L) :=
  if Loam.cut p w v ∧ Loam.cut p w (other v j) then
    2*Offset.value w v*Offset.value w (other v j)/denom w j v else 0

omit [NeZero L] in
theorem exact_scale (hw : 0 < w) (j v : Site L) :
    PairLog.sumSq (other v j) (𝑺+j) v = w^2*denom w j v := by
  simp only [PairLog.sumSq,denom,Balsa.radial hw,mul_pow,sq_abs]
  ring

theorem compare (hL : 4 ∣ L) (h : Scale x L (p^6) (1/p) w)
    (hp : 0 < p) (he : 0 ≤ ε) (he' : ε ≤ p^6)
    (hj : jac false ζ ≤ x^360) (hd : ‖land ζ-LZ.Q‖ ≤ x^350) (hz : height ζ ≤ ε*w)
    (σ : ℝ) (j v : Site L) :
    2*𝑾 false v*𝑾 false (other v j)*PairLog.propagator σ (other v j) (ζ+j) v ≤
      factor x p ε/w^2*fixed p w j v := by
  rw [fixed]
  split
  next hk =>
    have hm := inverse hL h hp he he' hj hd hz hk.1 hk.2 σ
    rw [exact_scale h.width] at hm
    have hh := mul_le_mul_of_nonneg_left hm
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Cress.weight_pos hp w false v))
        (Cress.weight_pos hp w false (other v j)))
    rw [Cress.weight,ite_eq_left hk.1,Cress.weight,ite_eq_left hk.2] at hh ⊢
    refine hh.trans_eq ?_
    change 2*Offset.value w v*Offset.value w (other v j)*
      (factor x p ε/(w^2*denom w j v)) = _
    simp only [div_eq_mul_inv,mul_inv];ring
  next hk =>
    by_cases h₀ : Loam.cut p w v
    · have hn : ¬Loam.cut p w (other v j) := fun hh => hk ⟨h₀,hh⟩
      simp [Cress.weight,hn]
    simp [Cress.weight,h₀]

theorem result (hL : 4 ∣ L) (h : Scale x L (p^6) (1/p) w)
    (hp : 0 < p) (hp' : p ≤ 1) (he : 0 ≤ ε) (he' : ε ≤ p^6)
    (hj : jac o ζ ≤ x^360) (hz : height ζ ≤ ε*w) (σ : ℝ) :
    Tulip.cross σ p w o ζ ≤ factor x p ε * Offset.avg w (fixed (L:=L) p w) := by
  have hw := h.width
  have hv := volume_pos L
  obtain ⟨i,hi⟩ := Balsa.select h
    (hz.trans (mul_le_of_le_one_left hw.le (he'.trans (pow_le_one₀ hp.le hp')))) hj
  have hh : jac false (spin L o i ζ) ≤ x^360 := by rw [spin_jac];exact hj
  have hk : height (spin L o i ζ) ≤ ε*w := by rw [spin_height];exact hz
  rw [Cove.turn σ p w o i,rotated]
  refine (div_le_div_of_nonneg_right
    (sum_le_sum fun j _ => sum_le_sum fun v _ => Cove.compare hL h hp he he' hh hi hk σ j v)
    (by positivity : 0 ≤ w*𝑉^2)).trans_eq ?_
  simp only [←mul_sum,Offset.avg]
  field_simp

end Cove
end Moat
