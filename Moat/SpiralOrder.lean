module

public import Moat.SpiralLog
public import Moat.LogPowerTransfer

/-! # Matching bounds including the power of the logarithm
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spiral
set_option exponentiation.threshold 3000
open Moat.Dual Moat.Spectral Moat.Aperture Moat.Side Moat.Seam Moat.Across
open Moat.Opposite Moat.Screen

variable {L N j n : ℕ} [NeZero L] {ψ : Wave (Site L)} {x y d w t : ℝ}


theorem log_root (h : Link x y) : √(ell (x^8)) = y^2/10 := by
  rw [show ell (x^8) = (y^2/10)^2 by linarith only [h.value],
    sqrt_sq (by positivity : 0 ≤ y^2/10)]

theorem finite (hψ : State .hard N ψ) (hx : 0 < x) (hs : x ≤ 1/10^1200)
    (hn : (N:ℝ) = x^8*volume L) (hl : 1 ≤ x^8*L) :
    x^20*volume L / (10^901 * √(ell (x^8))) < kinetic ψ := by
  obtain ⟨y,h⟩ := link hx hs
  have e := h.widths
  have hy := h.ypos
  obtain ⟨j,hj,hj',_⟩ := reach e.height_pos (e.le.trans
    (e.grow.trans (e.span.trans (e.sq.trans e.one))))
  have he : Fit L N j (angular x y) (normal x y) :=
    ⟨e,by rw [h.density];exact hn,h.steps hj'⟩
  refine lt_of_eq_of_lt ?_ (lower hψ he (by rw [h.density];exact hl) hj)
  rw [log_root h,hn,height,angular,normal]
  field_simp

end Spiral

open Real Filter Topology
set_option exponentiation.threshold 3000

theorem log_power_half : Spec.LogPower (10^901) (1/2) := by
  apply BoxTransfer.log_both (k:=1) (by positivity) (by positivity : 0 < (1:ℝ)/10^1200)
  intro L _ N ψ x hψ hx hx' hn hl
  rw [←sqrt_eq_rpow]
  rw [pow_one] at hl
  exact Spiral.finite hψ hx hx' hn hl

theorem lower_order : Spec.LowerOrder := by
  intro u
  have hi : 0 ≤ u.inverse := inv_nonneg.mpr u.strength_nonneg
  refine ⟨1/(10^901*(1+54*u.inverse)),by positivity,?_⟩
  filter_upwards [log_power_half] with n hb
  intro γ hγ
  refine le_trans ?_ (hb γ hγ u).1
  rw [diluteScale,←sqrt_eq_rpow]
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)

theorem matching_bounds : Spec.LowerOrder ∧ Spec.UpperOrder :=
  ⟨lower_order,upper_order⟩

end Moat
