module

public import Moat.SmoothTail
public import Moat.SmoothLp
public import Moat.ProfileDomain

/-! # Approximate the minimizer of (LZ3) in the weighted norm away from both axes
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LZ

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open scoped ContDiff

def Profile (d : Momentum → ℝ) : Prop :=
  ContDiff ℝ ∞ d ∧ HasCompactSupport d ∧ tsupport d ⊆ offAxes

theorem Profile.test {d : Momentum → ℝ} (hd : Profile d) (e : Arc) :
    Integrable (trialChart d e) fullMeasure :=
  trial_integrable hd.1.continuous hd.2.1 e

theorem gap_bound {D : Momentum} {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (r : ℝ) :
    K D * (v * r - dStar D)^2 ≤
      phaseI * (r - v * dStar D)^2 + 2 * (saving D * (v^2 - 1)^2) := by
  have hk := K_pos D
  have h₀ : v^2 ≤ 1 := by nlinarith [hv.1,hv.2]
  have h₁ := mul_le_mul_of_nonneg_right h₀ (sq_nonneg (r - v * dStar D))
  have h₂ : (v * r - dStar D)^2 ≤
      2 * (r - v * dStar D)^2 + 2 * (dStar D)^2 * (v^2 - 1)^2 := by
    nlinarith only [h₁,sq_nonneg (v*(r - v*dStar D) - dStar D * (v^2-1))]
  refine (mul_le_mul_of_nonneg_left h₂ hk.le).trans ?_
  rw [←dK]
  nlinarith only [mul_le_mul_of_nonneg_right (K_le D) (sq_nonneg (r-v*dStar D))]

theorem profile_density {ε : ℝ} (hε : 0 < ε) :
    ∃ d, Profile d ∧ (∫ D, K D * (d D - dStar D)^2) ≤ ε := by
  obtain ⟨φ,hφ,he⟩ := SmoothCut.exhaust offAxes_open
  have hpow (n) (x) : φ n x ^ 2 ∈ Set.Icc (0:ℝ) 1 := by
    have h := (hφ n).2.2.2 x
    exact ⟨sq_nonneg _,by nlinarith [h.1,h.2]⟩
  have ha : ∀ᵐ x : Momentum, ∀ᶠ n in atTop, φ n x ^ 2 = 1 := by
    filter_upwards [offAxes_ae] with x hx
    filter_upwards [he x hx] with n hn
    simp [hn]
  obtain ⟨hi,ht⟩ := SmoothCut.tail saving_integrable
    (fun n => (hφ n).1.continuous.pow 2) hpow ha
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε/4 by positivity))).exists
  obtain ⟨hu,hc,hs,hr⟩ := hφ m
  have hd : ∀ D, |dStar D| ≤ 2 := fun D => by
    rw [abs_of_nonpos (dStar_bounds D).2]
    linarith [(dStar_bounds D).1]
  have hI : 0 < phaseI := by linarith [K_pos 0,K_le 0]
  have hf := SmoothCut.trim (μ := 𝕍) dStar_measurable hd hu.continuous hc
  obtain ⟨g,hg,hc',hg'⟩ := SmoothCut.approximate hf
    (show 0 < ε/(2*phaseI) by positivity)
  have hp : Profile (fun x => φ m x * g x) :=
    ⟨hu.mul hg,hc.mul_right,tsupport_mul_subset_left.trans hs⟩
  refine ⟨_,hp,?_⟩
  have hl : MemLp g 2 (𝕍 : Measure Momentum) := hg.continuous.memLp_of_hasCompactSupport hc'
  have hh := SmoothCut.square (hl.sub hf)
  refine (integral_mono (gap_integrable hp.test)
    ((hh.const_mul phaseI).add ((hi m).const_mul 2)) (fun D => gap_bound (hr D) (g D))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hh.const_mul _) ((hi m).const_mul _),integral_const_mul,integral_const_mul]
  simp only [Pi.sub_apply]
  exact (add_le_add (show phaseI * _ ≤ ε/2 from
    (mul_le_mul_of_nonneg_left hg' hI.le).trans (by field_simp; linarith))
    (mul_le_mul_of_nonneg_left hm.le zero_le_two)).trans (by linarith)

theorem profile_inf {ε : ℝ} (hε : 0 < ε) :
    ∃ d, Profile d ∧ B₂ ≤ costFunctional d ∧ costFunctional d ≤ B₂ + ε := by
  obtain ⟨d,hd,he⟩ := profile_density (show 0 < ε*(2*(2*π)^2) by positivity)
  refine ⟨d,hd,(minimum hd.test).2,?_⟩
  rw [add_comm,← sub_le_iff_le_add,gap hd.test]
  exact (div_le_iff₀ (by positivity)).mpr he

end LZ
end Moat
