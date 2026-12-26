module

public import Moat.OffsetLimit

/-! # Weighted square of the unsymmetrized endpoint row
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Feather

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L]
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step radial
variable {u : ℝ × ℝ} {q k : Momentum} {a b c d r m : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

variable {j i P : Site L} {D v : Momentum} {U : Momentum × ℝ × ℝ}
variable {W : Site L → Site L → ℝ}

variable {d : Momentum → ℝ}

variable {l k p : Site L} {C t₀ δ τ : ℝ}
local notation "𝑺" => Duet.tip L

open Offset

def bill (d : Momentum → ℝ) (D : Momentum) := (N D+d D*K D)^2 * (1+‖D‖)
def amount (d : Momentum → ℝ) := (∫ D, bill d D) / (2*π)^2

theorem initial : Integrable (fun D => N D^2 * (1+‖D‖)) := by
  refine (envelope_integrable.const_mul (73728 * weightMass)).mono'
    (((N_measurable.pow_const 2).mul (measurable_const.add measurable_id.norm)).aestronglyMeasurable)
    (Eventually.of_forall fun D => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact N_weighted D

theorem test (hc : Continuous d) (hd : HasCompactSupport d) :
    Integrable (bill d) := by
  let F (D : Momentum) := (d D)^2 * (1+‖D‖)
  have hf : Continuous F := by unfold F; fun_prop
  have hg : Integrable F :=
    hf.integrable_of_hasCompactSupport (by unfold F; simp only [sq]; exact hd.mul_right.mul_right)
  have hm : Measurable (bill d) :=
    (((N_measurable.add (hc.measurable.mul K_measurable)).pow_const 2).mul
      (measurable_const.add measurable_id.norm))
  refine ((initial.const_mul 2).add (hg.const_mul (2*(phaseI/2)^2))).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun D => ?_)
  simp only [bill,Pi.add_apply,F,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ (N D+d D*K D)^2*(1+‖D‖) by positivity)]
  have he := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (K_pos D).le (K_le D) 2) (sq_nonneg (d D))
  have hh := mul_le_mul_of_nonneg_right (show (N D+d D*K D)^2 ≤
      2 * N D^2 + 2*(d D)^2*(phaseI/2)^2 by
    nlinarith only [he,sq_nonneg (N D-d D*K D)]) (by positivity : 0 ≤ 1+‖D‖)
  linarith only [hh]

theorem abs_test (hd : Profile d) : Integrable (bill fun D => |d D|) := by
  refine test hd.1.continuous.abs (hd.2.1.mono fun D h => ?_)
  exact fun he => h (by simp [he])

theorem bill_nonneg (d : Momentum → ℝ) (D : Momentum) : 0 ≤ bill d D := by
  unfold bill; positivity

theorem bound_K (D : Momentum) :
    smallK*(K D * (d D - dStar D)^2) ≤ bill d D := by
  have hk := K_pos D
  have hh : N D+d D*K D = (d D-dStar D)*K D := by rw [dStar]; field_simp; ring
  rw [bill,hh,mul_pow]
  have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < 1+‖D‖)).mp
    (K_lower D)) (mul_nonneg hk.le (sq_nonneg (d D-dStar D)))
  linarith only [he]

theorem finite_gap (hd : Profile d) :
    2*smallK * (Balance.price d - LZ.B) ≤ amount d := by
  rw [Balance.gap hd,amount,show 2*smallK *
      ((∫ D, K D*(d D-dStar D)^2)/(2*(2*π)^2)) =
        (∫ D, smallK*(K D*(d D-dStar D)^2))/(2*π)^2 by rw [integral_const_mul]; ring]
  exact div_le_div_of_nonneg_right (integral_mono ((gap_integrable hd.test).const_mul _)
    (test hd.1.continuous hd.2.1) bound_K) (sq_nonneg _)

end Feather
end Moat
