module

public import Moat.RibbonRate

/-! # Chart values of the two halves of the leading energy and the contact profile
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Gauge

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

def half (o : Bool) (q : Momentum) (t : ℝ) := part o (cost q) t
def contact (q : Momentum) (t : ℝ) := (Z q t)^2
def principal (q : Momentum) (t : ℝ) := 1/(t^2+cost q)

theorem half_minor (o : Bool) : minor (half o) := by
  intro q hc t
  rw [half,abs_of_nonneg (part_pos o hc t),←sum_parts hc]
  cases o
  · exact le_add_of_nonneg_right (part_pos _ hc t)
  · exact le_add_of_nonneg_left (part_pos _ hc t)

theorem chart (hm : ∀ e, Measurable (onChart G e))
    (ht : ∀ q, 0 < cost q → Integrable (G q) ∧ ∀ t, 0 ≤ G q t)
    (ho : ArcIntegrable (fun q => ∫ t, G q t)) :
    (∀ e, Integrable (onChart G e) chartMeasure) ∧
    Ribbon.total G = omega (fun q => ∫ t, G q t) :=
  ⟨fun e => (onChart_finite e (hm e) ht ho).1,
    sum_congr rfl fun e _ => (onChart_finite e (hm e) ht ho).2⟩

theorem principal_chart : (∀ e, Integrable (onChart principal e) chartMeasure) ∧
    Ribbon.total principal = phaseI := by
  have hm (e : Arc) : Measurable (onChart principal e) := by
    have hd := density_measurable
    have ha := (continuous_arc e).measurable
    unfold onChart principal cost J
    fun_prop
  obtain ⟨hi,he⟩ := chart hm (fun _ hc =>
    ⟨resolvent_integrable hc,fun t => by unfold principal;positivity⟩) phaseI_resolvent.1
  exact ⟨hi,he.trans phaseI_resolvent.2⟩

theorem half_chart (o : Bool) : (∀ e, Integrable (onChart (half o) e) chartMeasure) ∧
    Ribbon.total (half o) = phaseI/2 := by
  have hm (e : Arc) : Measurable (onChart (half o) e) := by
    have hd := density_measurable
    have ha := (continuous_arc e).measurable
    unfold onChart half part resp radial cost J
    cases o <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  have he (e : Arc) (z) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
      π/2 * (√(cost (arc e z)))⁻¹ = ∫ t, half o (arc e z) t := by
    unfold half
    rw [(half_int (cost_inside e z hz) o).2,div_eq_mul_inv (π/2)]
  obtain ⟨hi,h⟩ := chart hm (fun _ hc =>
    ⟨(half_int hc o).1,part_pos o hc⟩) ((invroot_integrable.const_mul (π/2)).congr he)
  refine ⟨hi,?_⟩
  rw [h,←omega_congr (F := fun q => π/2 * (√(cost q))⁻¹)
    (G:=fun q => ∫ t, half o q t) he,omega_const_mul,phaseI]
  ring

theorem contact_chart : (∀ e, Integrable (onChart contact e) chartMeasure) ∧
    Ribbon.total contact = contactD*phaseI^2 := by
  have hm (e : Arc) : Measurable (onChart contact e) := by
    have hd := density_measurable
    have ha := (continuous_arc e).measurable
    unfold onChart contact Z radial cost J
    fun_prop
  obtain ⟨hi,he⟩ := chart hm (fun _ hc =>
    ⟨radial_sq_integrable hc,fun t => sq_nonneg _⟩) contactD_radial.1
  refine ⟨hi,he.trans ?_⟩
  exact (div_eq_iff (pow_ne_zero _ phaseI_pos.ne')).mp contactD_radial.2

end Gauge
end Moat
