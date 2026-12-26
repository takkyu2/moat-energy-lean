module

public import Moat.MeltMass
public import Moat.BalancePlane
public import Moat.TransferChart

/-! # Integrable diagonal loss and its exact normal slice
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Balance

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ
variable {a b t : ℝ} {q : Momentum}

def loss (e : Arc) (x : Transfer.Chart) :=
  2 * (Z (arc e x.2.1) x.2.2)^2 * penaltyChart e x

theorem loss_integrable (e : Arc) : Integrable (loss e) fullMeasure := by
  have hm : Measurable (loss e) := by
    have hc := (continuous_arc e).measurable
    have hp := penaltyChart_measurable e
    unfold loss Z radial cost J
    fun_prop
  refine ((penaltyChart_integrable e).norm.const_mul 2).mono' hm.aestronglyMeasurable ?_
  filter_upwards [Transfer.interior] with x hx
  have hc := cost_inside e x.2.1 hx
  rw [loss,norm_mul,Real.norm_eq_abs (2*_ ^2 : ℝ),abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right zero_le_two (pow_le_one₀ (radial_pos hc _).le
      (radial_le_one hc _))) (norm_nonneg _)

def massChart (e : Arc) (x : ℝ × ℝ) :=
  Contour.density x.1 * (Z (arc e x.1) x.2)^2 *
    Melt.constantRow (arc e x.1) (x.2^2 + 2*cost (arc e x.1))

theorem shift_zero (hj : 0 < J q) (ht : t ≠ 0) :
    first q t - (Z q t)^2 * Melt.constantRow q (t^2+2*cost q) =
      (Z q t)^2 * (∫ D, 2 * penalty D q t) / (2*π)^2 * 2 := by
  rw [integrated hj ht,first,Melt.constantRow,log_abs,log_pow]
  norm_num
  field_simp
  ring

theorem shift_at (e : Arc) :
    (fun x => firstChart e x - massChart e x) =ᵐ[chartMeasure]
      fun x => 2 * (∫ D, loss e (D,x)) / (2*π)^2 := by
  have hm : ∀ᵐ x ∂chartMeasure, x.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae (avoid 0)
  filter_upwards [chart_inside,hm] with x hx ht
  have hj := J_inside e x.1 hx
  rw [firstChart,massChart,mul_assoc,←mul_sub,shift_zero hj ht]
  have hh (D : Momentum) : loss e (D,x) = (Contour.density x.1 * (Z (arc e x.1) x.2)^2) *
      (2 * penalty D (arc e x.1) x.2) := by
    simp only [loss,penaltyChart]
    ring
  simp_rw [hh,integral_const_mul]
  ring

end Balance
end Moat
