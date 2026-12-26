module

public import Moat.FacetGrid

/-! # Power accounting for the detector prices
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

theorem particles (hx : 0 < x) (hN : (N:ℝ) ≤ 2*x^1600*𝑉) :
    √N ≤ 2*x^800*√𝑉 := by
  have hv := volume_pos L
  rw [sqrt_le_iff,mul_pow,mul_pow,sq_sqrt hv.le]
  exact ⟨by positivity,by linarith only [hN,show 0 ≤ x^1600*𝑉 by positivity]⟩

theorem energy (hx : 0 < x) (hE : kinetic ψ ≤ x^4000*𝑉) :
    √(kinetic ψ) ≤ x^2000*√𝑉 := by
  have hv := volume_pos L
  rw [sqrt_le_iff,mul_pow,sq_sqrt hv.le]
  exact ⟨by positivity,by linarith only [hE]⟩

theorem price (hx : 0 < x) (hx' : x ≤ 1) (hN : (N:ℝ) ≤ 2*x^1600*𝑉) :
    per L N (x^404) (x^36) (x^1162) ≤ 3/x^387*√𝑉 := by
  have hv := volume_pos L
  rw [per,show √(x^404) = x^202 from root hx 202,show √(x^1162) = x^581 from root hx 581]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (particles hx hN) (by positivity))).trans ?_
  field_simp
  linarith only [pow_le_one₀ hx.le hx' (n:=19)]

theorem budget_power (hx : 0 < x) (hx' : x ≤ 1) (hN : (N:ℝ) ≤ 2*x^1600*𝑉)
    (hj : 4^j*x^1198 ≤ 12) :
    budget L N j (x^404) (x^36) (x^1162) ≤ 10^44/x^388*√𝑉 := by
  have hv := volume_pos L
  rw [budget]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (length hx hj)
      (by positivity : 0 ≤ (10:ℝ)^40)) (price hx hx' hN)
    (per_pos L N (by positivity) (by positivity) (by positivity)) (by positivity)).trans ?_
  field_simp
  norm_num

theorem start_power (hx : 0 < x) (hx' : x ≤ 1) (hN : (N:ℝ) ≤ 2*x^1600*𝑉)
    (hE : kinetic ψ ≤ x^4000*𝑉) (hj : 4^j*x^1198 ≤ 12) :
    x^1198*√N + 8*j*√(kinetic ψ) ≤ 10^5*x^1998*√𝑉 := by
  have hv := volume_pos L
  have hh : (j:ℝ) ≤ 2000/x := by linarith only [length hx hj]
  refine (add_le_add (mul_le_mul_of_nonneg_left (particles hx hN)
    (by positivity : 0 ≤ x^1198)) (mul_le_mul (mul_le_mul_of_nonneg_left hh
      (by norm_num : (0:ℝ) ≤ 8)) (energy hx hE) (sqrt_nonneg _) (by positivity))).trans ?_
  rw [show 8*(2000/x)*(x^2000*√𝑉) = 16000*x^1999*√𝑉 by field_simp; norm_num]
  linarith only [mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hx.le hx' (by decide : 1998 ≤ 1999)) (sqrt_nonneg 𝑉),
    show 0 ≤ x^1998*√𝑉 by positivity]

end Facet
end Moat
