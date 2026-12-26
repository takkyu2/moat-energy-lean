module

public import Moat.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The two contour constants and the cancellation at the axial endpoints
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

attribute [local instance 2000] SpecNumerals.two SpecNumerals.four SpecNumerals.five

namespace Contour

open MeasureTheory

/-- Endpoints carry zero arc length. The eight interiors are disjoint. -/
def omega (F : Momentum → ℝ) : ℝ :=
  ∑ e : Arc, ∫ z in Set.Ioo (0:ℝ) 1, density z * F (arc e z)

def ArcIntegrable (F : Momentum → ℝ) : Prop :=
  ∀ e : Arc, IntegrableOn (fun z => density z * F (arc e z)) (Set.Ioo (0:ℝ) 1)

/-- 𝓘 of (C1). -/
def phaseI := π * omega (fun q => (√(cost q))⁻¹)

/-- C_D of (AF2). -/
def contactD := π / (2*phaseI^2) * omega (fun q => √(cost q))

variable {z : ℝ}

theorem J_pos (e : Arc) (hz : z ∈ Set.Ioc (0:ℝ) 1) : 0 < J (arc e z) := by
  have hx := sx_pos (Set.Ioc_subset_Icc_self hz)
  have hy := sy_pos (Set.Ioc_subset_Icc_self hz)
  have := hz.1
  rw [jacobian_y]
  split <;> positivity

theorem cost_pos (e : Arc) (hz : z ∈ Set.Ioc (0:ℝ) 1) : 0 < cost (arc e z) :=
  mul_pos (by positivity) (J_pos e hz)

theorem continuous_J : Continuous J := by unfold J; fun_prop
theorem continuous_cost : Continuous cost := continuous_const.mul continuous_J

/-- Extension to [0,1] of the product of the Jacobian with c^(-1/2). -/
def inverseWeight (e : Arc) (z : ℝ) :=
  if e.1 then density z / √(4*π*sx z) else baseWeight z / √(4*π*sy z)

theorem continuous_weight (e : Arc) :
    ContinuousOn (inverseWeight e) (Set.Icc 0 1) := by
  unfold inverseWeight
  by_cases he : e.1 = true
  · simp only [he,ite_true]
    exact continuous_density.div (continuous_const.mul continuous_sx).sqrt.continuousOn
      (fun z hz => by have := sx_pos hz; positivity)
  · simp only [he]
    exact continuous_base.div (continuous_const.mul continuous_sy).sqrt.continuousOn
      (fun z hz => by have := sy_pos hz; positivity)

theorem cancel_axis (e : Arc) (hz : z ∈ Set.Ioc (0:ℝ) 1) :
    density z * (√(cost (arc e z)))⁻¹ = inverseWeight e z := by
  rw [cost,jacobian_y,inverseWeight]
  split
  · exact (div_eq_mul_inv _ _).symm
  · rw [show 4*π*(z^2*sy z) = z^2*(4*π*sy z) by ring,
      sqrt_mul (sq_nonneg _),sqrt_sq hz.1.le,density]
    have := hz.1
    rw [mul_inv,div_eq_mul_inv]
    field_simp

theorem pos_aux {f g : ℝ → ℝ} (hc : ContinuousOn g (Set.Icc 0 1))
    (h : Set.EqOn f g (Set.Ioo 0 1)) (hp : ∀ z ∈ Set.Ioc (0:ℝ) 1, 0 < g z) :
    IntegrableOn f (Set.Ioo 0 1) ∧ 0 < ∫ z in Set.Ioo (0:ℝ) 1, f z := by
  refine ⟨(hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun h.symm
    measurableSet_Ioo,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo h,←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_pos zero_lt_one hc (fun z hz => (hp z hz).le)
    ⟨1,⟨zero_le_one,le_rfl⟩,hp 1 ⟨zero_lt_one,le_rfl⟩⟩

theorem invroot_bounds (e : Arc) :
    IntegrableOn (fun z => density z * (√(cost (arc e z)))⁻¹) (Set.Ioo 0 1) ∧
    0 < ∫ z in Set.Ioo (0:ℝ) 1, density z * (√(cost (arc e z)))⁻¹ := by
  apply pos_aux (continuous_weight e) (fun z hz => cancel_axis e (Set.Ioo_subset_Ioc_self hz))
  intro z hz
  rw [←cancel_axis e hz,density]
  have := hz.1
  have := base_pos (Set.Ioc_subset_Icc_self hz)
  have := cost_pos e hz
  positivity

theorem root_bounds (e : Arc) :
    IntegrableOn (fun z => density z * √(cost (arc e z))) (Set.Ioo 0 1) ∧
    0 < ∫ z in Set.Ioo (0:ℝ) 1, density z * √(cost (arc e z)) := by
  apply pos_aux (continuous_density.mul
    (continuous_cost.comp (continuous_arc e)).sqrt.continuousOn) (Set.eqOn_refl _ _)
  intro z hz
  exact mul_pos (mul_pos hz.1 (base_pos (Set.Ioc_subset_Icc_self hz))) (sqrt_pos.mpr (cost_pos e hz))

theorem invroot_integrable : ArcIntegrable (fun q => (√(cost q))⁻¹) :=
  fun e => (invroot_bounds e).1

theorem root_integrable : ArcIntegrable (fun q => √(cost q)) :=
  fun e => (root_bounds e).1

theorem phaseI_pos : 0 < phaseI :=
  mul_pos pi_pos (sum_pos (fun e _ => (invroot_bounds e).2) univ_nonempty)

theorem contactD_pos : 0 < contactD := by
  have := phaseI_pos
  exact mul_pos (div_pos pi_pos (by positivity)) (sum_pos (fun e _ => (root_bounds e).2) univ_nonempty)

end Contour
end Moat
