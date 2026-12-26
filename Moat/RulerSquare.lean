module

public import Moat.RulerNormalize

/-! # Removing the square roots in the canonical lower bound
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ruler
variable {L N : ℕ} {a x y : ℝ}
local notation "𝑰" => Contour.phaseI
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝜀" => (32*𝒆+y^(-4:ℤ))
local notation "𝒏" => x^1600
local notation "𝒘" => (x^800/y)
local notation "𝑹" => (𝒏*volume L)
local notation "𝒦" => (𝑰/2+buffer a/y^2)
set_option exponentiation.threshold 6000
theorem square {n V w k e d c D : ℝ} (hn : 0 < n) (hv : 0 < V) (hw : 0 < w)
    (hk : 0 < k) (he : 0 < e) (hc : 0 ≤ c) (hd : 0 < 1-2*d) (hp : 0 < D)
    (hb : 4*(k*((1+10*e)/2)+e) ≤ D * (1-2*d)^2)
    (h : n*V/2 ≤ √(k/w*((1+10*e)/2*V)+e/w*V)*√c+d*(n*V)) :
    n^2*w/D*V ≤ c := by
  have hr : (1-2*d)*(n*V) ≤ 2*(√(k/w*((1+10*e)/2*V)+e/w*V)*√c) := by
    linarith only [h]
  have hs := pow_le_pow_left₀ (by positivity) hr 2
  rw [mul_pow,mul_pow (2:ℝ),mul_pow (√_),sq_sqrt (by positivity),sq_sqrt hc] at hs
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ (show 0 < (1-2*d)^2*V by positivity)
  calc
    _ = ((1-2*d)^2*(n*V)^2)*w := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hw.le
    _ = 4*(k*((1+10*e)/2)+e)*(V*c) := by field_simp;ring
    _ ≤ D*(1-2*d)^2*(V*c) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by ring

theorem finite_cost [NeZero L] (s : Base L x y) (ha : 0 ≤ a) (hy : ample a y)
    (hl : -log x ≤ y^2) (ho : log (1/𝒘) ≤ y^2/2+1)
    (q : Particles s N) {ψ : Wave (Site L)} (hψ : State .hard N ψ)
    (he : kinetic ψ ≤ x^4000*volume L) :
    aim a x y*volume L ≤ Truncated.cost a ψ := by
  have hu := (s.inflation ha).trans (s.compensation ha)
  have hr : 0 < 1-2*𝜀 := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) s.half_remains
  have hk : 0 < 𝒦 := add_pos (div_pos Contour.phaseI_pos (by norm_num))
    (div_pos (buffer_pos ha) (pow_pos s.pos _))
  exact square s.density.pos s.volume_bound.pos s.width.pos hk s.eps
    (Truncated.positive ha ψ) hr (divisor_pos ha y) hu (finite s ha hy hl ho q hψ he)

end Ruler
end Moat
