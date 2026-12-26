module

public import Moat.RibbonSine

/-! # An integrable radial majorant for errors in retained cells
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ribbon

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords Shear
open Drift hiding step
variable {u : ℝ × ℝ} {q k : Momentum} {a b r : ℝ}

theorem density_le_z (hz : z ∈ Set.Ioo (0:ℝ) 1) : Contour.density z ≤ z :=
  mul_le_of_le_one_right hz.1.le (base_le (Set.Ioo_subset_Icc_self hz))

theorem density_bound (hz : z ∈ Set.Ioo (0:ℝ) 1) : |Contour.density z| ≤ 1 := by
  rw [abs_of_pos (density_pos hz)]
  exact (density_le_z hz).trans hz.2.le

def envelope (a : ℝ) (u : ℝ × ℝ) := 1/(u.2^2 + a)

theorem envelope_test (ha : 0 < a) :
    Integrable (envelope a) chartMeasure ∧
    (∫ u, envelope a u ∂chartMeasure) = π / √a := by
  have hi : Integrable (envelope a) chartMeasure := by
    have hm : Measurable (envelope a) := by unfold envelope; fun_prop
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun _ => resolvent_integrable ha,?_⟩
    change IntegrableOn (fun _ : ℝ => ∫ t : ℝ, ‖(1:ℝ)/(t^2+a)‖) (Set.Ioo (0:ℝ) 1)
    exact (integrableOn_const isCompact_Icc.measure_lt_top.ne).mono_set Set.Ioo_subset_Icc_self
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp only [envelope,resolvent_integral ha,setIntegral_const,Real.volume_real_Ioo]
  norm_num

theorem scaled_envelope (h : Small x) (ht : |t| ≤ 2/x) :
    2*x^10 ≤ x^6 * (1/(t^2+1)) := by
  have hx := h.pos
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity : 0 < t^2+1)]
  have hh := (sq_le_sq.mpr (ht.trans (le_abs_self _)))
  refine (mul_le_mul_of_nonneg_left (add_le_add hh (le_refl (1:ℝ)))
    (show 0 ≤ 2*x^10 by positivity)).trans ?_
  rw [show 2*x^10*((2/x)^2+1) = 8*x^8 + 2*x^10 by field_simp;ring]
  linarith only [h.mono (i:=8) (j:=10),h.drop (i:=6) (j:=8) (C:=10)]

end Ribbon
end Moat
