module

public import Moat.AtlasNode

/-! # Uniform truncation of a Cauchy profile away from zero and infinity
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Atlas
variable {B : ℕ} [NeZero B] {i j : ZMod B} {x y a b c d t u v w : ℝ}

def cut (K : ℝ) := {x : ℝ | |x| ≤ K} ∩ {x : ℝ | 1 ≤ K*|x|}

def profile (x : ℝ) := 1/(x^2+1)

theorem cut_meas (K : ℝ) : MeasurableSet (cut K) :=
  (measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le measurable_const (by fun_prop))

theorem cut_mono : Monotone cut := by
  intro a b hab x hx
  exact ⟨hx.1.trans hab,hx.2.trans (mul_le_mul_of_nonneg_right hab (abs_nonneg _))⟩

theorem cut_union : (⋃ K, cut K) = ({(0:ℝ)} : Set ℝ)ᶜ := by
  ext x
  rw [Set.mem_iUnion,Set.mem_compl_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨K,h⟩ rfl
    have : 1 ≤ K*|(0:ℝ)| := h.2
    norm_num at this
  · intro hx
    refine ⟨max |x| |x|⁻¹, le_max_left |x| |x|⁻¹,?_⟩
    exact (inv_mul_cancel₀ (abs_ne_zero.mpr hx)).symm.le.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))

theorem int_profile : Integrable profile := Contour.resolvent_integrable zero_lt_one

theorem cut_limit : Tendsto (fun K => ∫ t in cut K, profile t) atTop (𝓝 π) := by
  have h := tendsto_setIntegral_of_monotone cut_meas cut_mono int_profile.integrableOn
  have he : ({(0:ℝ)} : Set ℝ)ᶜ =ᵐ[MeasureTheory.volume] Set.univ := by
    simp
  have hi : (∫ x, profile x) = π := by
    simpa only [sqrt_one,div_one,profile] using Contour.resolvent_integral zero_lt_one
  rwa [cut_union,setIntegral_congr_set he,setIntegral_univ,hi] at h

theorem cutoff (ha : a < 1) : ∃ K : ℝ, 1 ≤ K ∧ a*π ≤ ∫ t in cut K, profile t :=
  ((eventually_ge_atTop 1).and
    ((cut_limit.eventually (lt_mem_nhds (mul_lt_of_lt_one_left pi_pos ha))).mono
      (fun _ h => le_of_lt h))).exists

theorem profile_sum {K : ℝ} {f : ZMod B → ℝ} {r : ℝ}
    (hK : r*π ≤ ∫ z in cut K, profile z)
    (hc : 0 ≤ c) (hb : b ≠ 0)
    (hr : ∀ x ∈ cut K, a+b*x ∈ Set.Ico (-π) π)
    (hf : ∀ i, 0 ≤ f i)
    (he : ∀ x ∈ cut K, ∀ i, |node i - (a+b*x)| ≤ step B → c*profile x ≤ f i) :
    |b| * (c * (r*π)) ≤ step B * ∑ i, f i := by
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK hc)
    (abs_nonneg b)) ?_
  rw [←integral_const_mul]
  exact affine (cut_meas _) (int_profile.integrableOn.const_mul c) hb hr hf he

end Atlas
end Moat
