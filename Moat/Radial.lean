module

public import Moat.Constants
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Exact integration in the rescaled normal direction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Contour

open MeasureTheory

def radial (c t : ℝ) := c / (t^2 + c)

variable {c : ℝ}

theorem radial_pos (hc : 0 < c) (t : ℝ) : 0 < radial c t := by
  unfold radial
  positivity

theorem radial_le_one (hc : 0 < c) (t : ℝ) : radial c t ≤ 1 :=
  (div_le_one (by positivity : 0 < t^2+c)).mpr (le_add_of_nonneg_left (sq_nonneg t))

theorem radial_eq (hc : 0 < c) : radial c = fun t => (1+((√c)⁻¹*t)^2)⁻¹ := by
  ext t
  rw [radial,mul_pow,inv_pow,sq_sqrt hc.le,←div_eq_inv_mul,one_add_div hc.ne',inv_div,add_comm]

theorem radial_integrable (hc : 0 < c) : Integrable (radial c) := by
  rw [radial_eq hc]
  exact integrable_inv_one_add_mul_sq (by positivity)

theorem radial_integral (hc : 0 < c) : (∫ t, radial c t) = π * √c := by
  rw [radial_eq hc,integral_univ_inv_one_add_mul_sq,abs_of_pos (by positivity),div_inv_eq_mul]

theorem resolvent_eq (hc : 0 < c) :
    (fun t : ℝ => 1/(t^2+c)) = fun t => radial c t / c := by
  ext t
  unfold radial
  field_simp

theorem resolvent_integrable (hc : 0 < c) : Integrable (fun t : ℝ => 1/(t^2+c)) := by
  rw [resolvent_eq hc]
  exact (radial_integrable hc).div_const _

theorem resolvent_integral (hc : 0 < c) : (∫ t : ℝ, 1/(t^2+c)) = π / √c := by
  rw [resolvent_eq hc,integral_div,radial_integral hc]
  have := sqrt_pos.mpr hc
  field_simp
  rw [sq_sqrt hc.le]

theorem radial_sq_integrable (hc : 0 < c) : Integrable (fun t => (radial c t)^2) := by
  apply (radial_integrable hc).mono' ((radial_integrable hc).aestronglyMeasurable.pow 2)
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_of_le_one (radial_pos hc t).le (radial_le_one hc t) (by decide)

theorem radial_deriv (hc : 0 < c) (x : ℝ) :
    HasDerivAt (fun t => t * radial c t) (2*(radial c x)^2 - radial c x) x := by
  have h := (hasDerivAt_id' x).mul ((hasDerivAt_const x c).div
    (((hasDerivAt_id' x).pow 2).add_const c) (by dsimp; positivity))
  convert h using 1
  · rfl
  dsimp [radial]
  field_simp
  ring

theorem radial_tail (c : ℝ) :
    (fun t => t * radial c t) = fun t => c * (t+c*t⁻¹)⁻¹ := by
  ext t
  by_cases ht : t = 0
  · simp [ht]
  rw [show t+c*t⁻¹ = (t^2+c)/t by field_simp,inv_div,radial]
  ring

theorem radial_sq_integral (hc : 0 < c) :
    (∫ t, (radial c t)^2) = π/2 * √c := by
  have h₁ : Tendsto (fun t => t * radial c t) atBot (𝓝 0) := by
    rw [radial_tail c]
    simpa using ((tendsto_id.atBot_add
      (tendsto_inv_atBot_zero.const_mul c)).inv_tendsto_atBot.const_mul c)
  have h₂ : Tendsto (fun t => t * radial c t) atTop (𝓝 0) := by
    rw [radial_tail c]
    simpa using ((tendsto_id.atTop_add
      (tendsto_inv_atTop_zero.const_mul c)).inv_tendsto_atTop.const_mul c)
  have h := integral_of_hasDerivAt_of_tendsto (radial_deriv hc)
    (((radial_sq_integrable hc).const_mul 2).sub (radial_integrable hc)) h₁ h₂
  rw [integral_sub ((radial_sq_integrable hc).const_mul _) (radial_integrable hc),
    integral_const_mul,radial_integral hc] at h
  linarith

variable {F G : Momentum → ℝ}

theorem omega_congr (h : ∀ (e : Arc) z, z ∈ Set.Ioo (0:ℝ) 1 → F (arc e z) = G (arc e z)) :
    omega F = omega G := by
  refine sum_congr rfl fun e _ => setIntegral_congr_fun measurableSet_Ioo ?_
  intro z hz
  exact congrArg (density z * ·) (h e z hz)

theorem ArcIntegrable.congr (hf : ArcIntegrable F)
    (h : ∀ (e : Arc) z, z ∈ Set.Ioo (0:ℝ) 1 → F (arc e z) = G (arc e z)) :
    ArcIntegrable G :=
  fun e => (hf e).congr_fun (fun z hz => congrArg (density z * ·) (h e z hz)) measurableSet_Ioo

theorem omega_const_mul (r : ℝ) (F : Momentum → ℝ) :
    omega (fun q => r * F q) = r * omega F := by
  unfold omega
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp_rw [mul_left_comm (density _) r,integral_const_mul]

theorem ArcIntegrable.const_mul (hf : ArcIntegrable F) (r : ℝ) :
    ArcIntegrable (fun q => r * F q) := by
  intro e
  simp_rw [mul_left_comm (density _) r]
  exact Integrable.const_mul (hf e) r

theorem omega_add (hf : ArcIntegrable F) (hg : ArcIntegrable G) :
    omega (fun q => F q + G q) = omega F + omega G := by
  unfold omega
  rw [←sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp_rw [mul_add]
  exact integral_add (hf e) (hg e)

theorem ArcIntegrable.add (hf : ArcIntegrable F) (hg : ArcIntegrable G) :
    ArcIntegrable (fun q => F q + G q) := by
  intro e
  simp_rw [mul_add]
  exact Integrable.add (hf e) (hg e)

theorem phaseI_resolvent :
    ArcIntegrable (fun q => ∫ t : ℝ, 1/(t^2+cost q)) ∧
    omega (fun q => ∫ t : ℝ, 1/(t^2+cost q)) = phaseI := by
  have he (e : Arc) (z : ℝ) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
      π * (√(cost (arc e z)))⁻¹ = ∫ t : ℝ, 1/(t^2+cost (arc e z)) := by
    rw [resolvent_integral (cost_pos e (Set.Ioo_subset_Ioc_self hz)),div_eq_mul_inv]
  exact ⟨(invroot_integrable.const_mul π).congr he,
    (omega_congr (F := fun q => π * (√(cost q))⁻¹) he).symm.trans (omega_const_mul _ _)⟩

theorem contactD_radial :
    ArcIntegrable (fun q => ∫ t, (radial (cost q) t)^2) ∧
    omega (fun q => ∫ t, (radial (cost q) t)^2) / phaseI^2 = contactD := by
  have he (e : Arc) (z : ℝ) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
      π/2 * √(cost (arc e z)) = ∫ t, (radial (cost (arc e z)) t)^2 :=
    (radial_sq_integral (cost_pos e (Set.Ioo_subset_Ioc_self hz))).symm
  refine ⟨(root_integrable.const_mul (π/2)).congr he,?_⟩
  rw [←omega_congr (F := fun q => π/2 * √(cost q))
      (G := fun q => ∫ t, (radial (cost q) t)^2) he,
    omega_const_mul,contactD]
  ring

end Contour
end Moat
