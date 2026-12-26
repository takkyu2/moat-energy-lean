module

public import Moat.AtlasLog

/-! # Restricting the eight contour charts to compact interiors
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Tube
open Moat.Contour
variable {B : ℕ} [NeZero B] {i j : ZMod B}
    {e : Arc} {z u v x y t β δ K r a b w M : ℝ}

def core (β : ℝ) := Set.Icc β (1-β)

def retain (N : ℝ) := {z : ℝ | 1 ≤ N*z} ∩ {z : ℝ | 1 ≤ N*(1-z)}

def integrand (e : Arc) (z : ℝ) := Contour.density z * (√(cost (arc e z)))⁻¹

theorem core_sub (hβ : 0 < β) : core β ⊆ Set.Ioo (0:ℝ) 1 :=
  fun _ hz => ⟨hβ.trans_le hz.1,by linarith [hz.2]⟩

theorem retain_eq {N : ℝ} (h : 0 < N) : retain N = core (1/N) := by
  ext x
  change (1 ≤ N*x ∧ 1 ≤ N*(1-x)) ↔ (1/N ≤ x ∧ x ≤ 1-1/N)
  rw [div_le_iff₀' h,le_sub_comm,div_le_iff₀' h]

theorem retain_union : (⋃ N, retain N) = Set.Ioo (0:ℝ) 1 := by
  ext z
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨N,hN⟩
    have h₁ : 1 ≤ N*z := hN.1
    have h₂ : 1 ≤ N*(1-z) := hN.2
    have hn : 0 < N := by linarith
    rw [retain_eq hn] at hN
    exact core_sub (by positivity) hN
  · intro hz
    have hp : 0 < 1-z := by linarith [hz.2]
    refine ⟨max (1/z) (1/(1-z)),?_⟩
    exact ⟨(div_le_iff₀ hz.1).mp (le_max_left ..),(div_le_iff₀ hp).mp (le_max_right ..)⟩

theorem retain_mono : Monotone retain := by
  intro n m h z hz
  have ht := show z ∈ Set.Ioo (0:ℝ) 1 by
    rw [←retain_union]
    exact Set.mem_iUnion.mpr ⟨n,hz⟩
  exact ⟨hz.1.trans (mul_le_mul_of_nonneg_right h ht.1.le),
    hz.2.trans (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ht.2.le))⟩

theorem retain_meas (N : ℝ) : MeasurableSet (retain N) :=
  (measurableSet_le measurable_const (by fun_prop)).inter
    (measurableSet_le measurable_const (by fun_prop))

theorem integral_limit (e : Arc) :
    Tendsto (fun N => ∫ z in retain N, integrand e z) atTop
      (𝓝 (∫ z in Set.Ioo (0:ℝ) 1, integrand e z)) := by
  rw [←retain_union]
  exact tendsto_setIntegral_of_monotone retain_meas retain_mono
    (by rw [retain_union];exact (invroot_bounds e).1)

theorem interiors (hr : r < 1) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1/3 ∧
      r*phaseI ≤ π * ∑ e : Arc, ∫ z in core β, integrand e z := by
  have he : Tendsto (fun N => π * ∑ e : Arc, ∫ z in retain N, integrand e z)
      atTop (𝓝 phaseI) :=
    tendsto_const_nhds.mul (tendsto_finsetSum _ (fun e _ => integral_limit e))
  obtain ⟨N,hN,h⟩ := ((eventually_ge_atTop 3).and
    (he.eventually (lt_mem_nhds (mul_lt_of_lt_one_left phaseI_pos hr)))).exists
  have hn : 0 < N := by linarith
  simp_rw [retain_eq hn] at h
  exact ⟨1/N,by positivity,one_div_le_one_div_of_le (by norm_num) hN,h.le⟩

theorem first_cos (e : Arc) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    cos (arc e z).1 = if e.1 then 1-coord z else coord z := by
  have hh := Set.Ioo_subset_Icc_self hz
  unfold arc act
  split <;> simp [cos_x hh,cos_y hh]

theorem second_cos (e : Arc) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    cos (arc e z).2 = if e.1 then coord z else 1-coord z := by
  have hh := Set.Ioo_subset_Icc_self hz
  unfold arc act
  split <;> simp [cos_x hh,cos_y hh]

theorem horizontal_inj (e : Arc) (hβ : 0 < β) :
    Set.InjOn (fun z => (arc e z).1) (core β) := by
  intro z hz t ht he
  have h₁ := core_sub hβ hz
  have h₂ := core_sub hβ ht
  have hc := congrArg cos he
  change cos (arc e z).1 = cos (arc e t).1 at hc
  rw [first_cos e h₁,first_cos e h₂] at hc
  have hv : coord z = coord t := by split at hc <;> linarith
  exact (pow_left_inj₀ h₁.1.le h₂.1.le (by decide : (4:ℕ) ≠ 0)).mp
    ((div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp hv)

theorem horizontal_area (e : Arc) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    |(tangent e z).1| = (2*π)^2 * Contour.density z * J (arc e z) := by
  have hc := Set.Ioo_subset_Icc_self hz
  have hx := sx_pos hc
  have hy := sy_pos hc
  have ht := hz.1
  rw [jacobian_y,tangent,act]
  simp only [abs_mul,abs_sign,one_mul,Contour.density,baseWeight]
  split
  · rw [dy,abs_of_pos (by positivity)]
    field_simp
  · rw [dx,abs_div,abs_neg,abs_of_pos hx,abs_of_pos (by positivity)]
    field_simp

end Tube
end Moat
