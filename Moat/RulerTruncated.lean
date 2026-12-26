module

public import Moat.RulerSquare
public import Moat.TruncatedBulk

/-! # Comparison with the uncapped fixed repulsion model and the hard wall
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
open Moat.Truncated
variable {u : Repulsion}
local notation "𝜇" => lossPrice u
local notation "𝑷" => parameter u
/-- A strictly positive comparison parameter also at the hard wall. -/
def comparison (u : Repulsion) := parameter u + 1

theorem comparison_pos (u : Repulsion) : 0 < comparison u :=
  add_pos_of_nonneg_of_pos (parameter_nonneg u) one_pos

theorem compare_cost [NeZero L] (u : Repulsion) (ψ : Wave (Site L)) :
    Truncated.cost (comparison u) ψ ≤ Truncated.cost (parameter u) ψ := by
  have hp := parameter_nonneg u
  have he (t : ℝ) : symbol (comparison u) t ≤ symbol (parameter u) t := by
    unfold symbol
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le)
        (sq_nonneg _)))
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (he _) (sq_nonneg _)

theorem base_eventually (hx : 0 < x) (hy : 10^200 ≤ y) (hs : x*y^depth ≤ 1) :
    ∀ᶠ L : ℕ in atTop, Base L x y := by
  have hL : Tendsto (fun L : ℕ => x^size*(L:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (pow_pos hx _)
  filter_upwards [hL.eventually (eventually_ge_atTop 1)] with L h
  exact ⟨hx,hy,hs,by rw [mul_comm];exact h⟩

namespace Base
variable (s : Base L x y)
include s

theorem comparison_loss (ha : 0 ≤ a) (hy : ample a y) (hμ : 1/y ≤ 𝜇) :
    aim a x y ≤ 𝜇*(𝒆*𝒏) := by
  apply (div_le_iff₀ (divisor_pos ha y)).mpr
  have hh := s.tolerance.mul s.density
  have hd := (s.unit.div s.log_base).mul hh
  exact ((s.density.pow 2).mul s.width).le (hd.mul (s.phase hy)) |>.trans
    (mul_le_mul (mul_le_mul_of_nonneg_right hμ hh.pos.le) (divisor_ge ha y)
      Contour.phaseI_pos.le (hd.pos.le.trans (mul_le_mul_of_nonneg_right hμ hh.pos.le)))

theorem comparison_ceiling (ha : 0 ≤ a) (hu : 1+9*𝑷 ≤ 𝑰*y) :
    (1+9*𝑷)*aim a x y ≤ x^4000 := by
  have ht := s.pos
  have hi := divisor_pos ha y
  have hc := hu.trans (mul_le_mul_of_nonneg_right (divisor_ge ha y) ht.le)
  have he : aim a x y = x^4000/(divisor a y*y) := by
    unfold aim
    field_simp
  rw [he,←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (1+9*𝑷)]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

end Base

end Ruler
end Moat
