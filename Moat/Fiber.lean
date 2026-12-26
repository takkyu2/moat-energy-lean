module

public import Moat.SillSignal
public import Moat.TubeGrid
public import Moat.Radial

/-! # The two positive radial profiles have identical integral
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fiber
open MeasureTheory Moat.Contour Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k q : Site L} {e : Arc}
    {α δ ε η A B C d ρ w a b c r t x y z u v : ℝ}

def resp (c t : ℝ) := t/(t^2+c)

def part (o : Bool) (c t : ℝ) :=
  if o then radial c t ^ 2 / c else resp c t ^ 2

def major (o : Bool) (η c t : ℝ) := part o c t + η * (1/(t^2+c))

theorem part_pos (o : Bool) (hc : 0 < c) (t : ℝ) : 0 ≤ part o c t := by
  unfold part
  split <;> positivity

theorem major_pos (o : Bool) (hη : 0 < η) (hc : 0 < c) (t : ℝ) : 0 ≤ major o η c t :=
  add_nonneg (part_pos o hc t) (by positivity)

theorem radial_eq (hc : 0 < c) (t : ℝ) : 1 - t*resp c t = radial c t := by
  have : 0 < t^2+c := by positivity
  rw [resp,radial]
  field_simp
  ring

theorem sum_parts (hc : 0 < c) (t : ℝ) :
    part false c t + part true c t = 1/(t^2+c) := by
  have : 0 < t^2+c := by positivity
  simp only [part,Bool.false_eq_true,↓reduceIte,radial,resp]
  field_simp

theorem half_int (hc : 0 < c) (o : Bool) :
    Integrable (part o c) ∧ (∫ t, part o c t) = π/2 / √c := by
  have hi : Integrable (part true c) := (radial_sq_integrable hc).div_const c
  have he : (∫ t, part true c t) = π/2 / √c := by
    simp only [part,↓reduceIte,integral_div,radial_sq_integral hc]
    have := sqrt_pos.mpr hc
    field_simp
    rw [sq_sqrt hc.le]
  cases o
  · rw [show part false c = fun t => 1/(t^2+c)-part true c t
      from funext fun t => eq_sub_of_add_eq (sum_parts hc t)]
    refine ⟨(resolvent_integrable hc).sub hi,?_⟩
    rw [integral_sub (resolvent_integrable hc) hi,resolvent_integral hc,he]
    ring
  · exact ⟨hi,he⟩

theorem major_int (o : Bool) (η : ℝ) (hc : 0 < c) :
    Integrable (major o η c) ∧ (∫ t, major o η c t) = (1/2+η) * (π / √c) := by
  obtain ⟨hi,he⟩ := half_int hc o
  have hj := (resolvent_integrable hc).const_mul η
  refine ⟨hi.add hj,?_⟩
  unfold major
  rw [integral_add hi hj,integral_const_mul,resolvent_integral hc,he]
  ring

end Fiber
end Moat
