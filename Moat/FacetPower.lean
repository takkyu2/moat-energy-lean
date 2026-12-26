module

public import Moat.FacetFactors

/-! # Every contribution to the escape is smaller than the density by a power
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Facet

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
set_option exponentiation.threshold 6000
variable {x : ℝ} {j : ℕ}

theorem trace_power (hx : 0 < x) (hx' : x ≤ 1) (hN : (N:ℝ) ≤ 2*x^1600*𝑉)
    (hE : kinetic ψ ≤ x^4000*𝑉) (hj : 4^j*x^1198 ≤ 12) :
    traceCost ψ N j (x^404) (x^36) (x^1198) (x^1162) ≤ 10^49*x^1602*𝑉 := by
  have hv := volume_pos L
  refine (mul_le_mul (budget_power hx hx' hN hj) (start_power hx hx' hN hE hj)
    (by positivity) (by positivity)).trans ?_
  calc
    _ = 10^49*x^1610*𝑉 := by
      rw [show 10^44/x^388*√𝑉 * (10^5*x^1998*√𝑉) =
        10^44/x^388 * (10^5*x^1998) * (√𝑉)^2 by ring,sq_sqrt hv.le]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hx.le hx' (by decide)) (by positivity)) hv.le

theorem escape_power (hx : 0 < x) (hx' : x ≤ 1/10^100) (hN : (N:ℝ) ≤ 2*x^1600*𝑉)
    (hE : kinetic ψ ≤ x^4000*𝑉) (hj : 4^j*x^1198 ≤ 12) :
    escape ψ N j (x^404) (x^36) (x^1198) (x^1162) ≤ x^1601*𝑉 := by
  have hv := volume_pos L
  have hu : x ≤ 1 := by linarith only [hx']
  have h₁ := trace_power hx hu hN hE hj
  have h₂ : √(x^404)*cost ψ (x^1198) ≤ x^1603*𝑉 := by
    rw [cost,←sqrt_mul (by positivity),sqrt_le_iff]
    refine ⟨by positivity,(mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE hv.le) (by positivity)) (by positivity)).trans_eq ?_⟩
    field_simp
  have h₃ : cost ψ (x^404) ≤ x^1798*𝑉 := by
    rw [cost,sqrt_le_iff]
    refine ⟨by positivity,(div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE hv.le) (by positivity)).trans_eq ?_⟩
    field_simp
  have h₄ : kinetic ψ/(x^1198)^2 ≤ x^1604*𝑉 := by
    refine (div_le_div_of_nonneg_right hE (by positivity)).trans_eq ?_
    field_simp
  have hl (n : ℕ) (hn : 1602 ≤ n) : x^n*𝑉 ≤ x^1602*𝑉 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx.le hu hn) hv.le
  have h₅ := mul_le_mul_of_nonneg_right hx' (show 0 ≤ x^1601*𝑉 by positivity)
  rw [escape,arcCost]
  linarith only [h₁,h₂.trans (hl _ (by decide)),h₃.trans (hl _ (by decide)),
    h₄.trans (hl _ (by decide)),h₅,show 0 ≤ x^1601*𝑉 by positivity]

end Facet
end Moat
