module

public import Moat.OffsetArea

/-! # The expanding window has negligible integrated interpolation error
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Offset

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L] {K : Site L}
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

def cube (r s : ℝ) := Set.Icc (-r) r ×ˢ Set.Icc (-s) s
def box (x : ℝ) : Set (Momentum × ℝ × ℝ) := cube (2/x^7) (2/x^7) ×ˢ (Set.univ ×ˢ Set.Icc (-(2/x)) (2/x))

theorem measurable_box (x : ℝ) : MeasurableSet (box x) :=
  (measurableSet_Icc.prod measurableSet_Icc).prod (MeasurableSet.univ.prod measurableSet_Icc)

theorem mem_box (hd : ‖D‖ ≤ 2/x^7) (ht : |u.2| ≤ 2/x) :
    (D,u) ∈ box x :=
  ⟨⟨abs_le.mp ((dx_le _).trans hd),abs_le.mp ((dy_le _).trans hd)⟩,Set.mem_univ _,abs_le.mp ht⟩

theorem volume_box (hx : 0 < x) : fullMeasure (box x) = ENNReal.ofReal (64/x^15) := by
  rw [box,cube,fullMeasure,Measure.prod_prod,chartMeasure,Measure.prod_prod,
    Measure.restrict_apply_univ,Measure.volume_eq_prod,Measure.prod_prod,
    Real.volume_Ioo]
  simp only [Real.volume_Icc,sub_zero,sub_neg_eq_add,ENNReal.ofReal_one,one_mul]
  rw [←ENNReal.ofReal_mul (by positivity)]
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

def allowance (x : ℝ) := (box x).indicator (fun _ => x^18)

theorem allowance_test (hx : 0 < x) : Integrable (allowance x) fullMeasure ∧
    (∫ U, allowance x U ∂fullMeasure) = 64*x^3 := by
  refine ⟨(integrable_indicator_iff (measurable_box x)).mpr
    (integrableOn_const (by rw [volume_box hx];exact ENNReal.ofReal_ne_top)),?_⟩
  rw [allowance,integral_indicator (measurable_box x),setIntegral_const,smul_eq_mul,
    measureReal_def,volume_box hx,ENNReal.toReal_ofReal (by positivity)]
  field_simp

end Offset
end Moat
