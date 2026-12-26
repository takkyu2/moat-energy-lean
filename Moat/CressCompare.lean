module

public import Moat.CressTrim

/-! # Uniform chart quadrature with a punctured radial window
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cress
open Contour LZ Tiles Ribbon Chords
open Shear hiding Arc
open Drift hiding step radial
variable {L : ℕ} [NeZero L] {K P v ζ : Site L} {o i : Bool}
    {x w α B p r t a b c d : ℝ} {q k m : Momentum}
set_option exponentiation.threshold 5000

open MeasureTheory Fiber
variable {e : Contour.Arc} {u : ℝ × ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑭" => Balsa.finite
local notation "𝑸" => Contour.arc e (Prod.fst u)
local notation "𝒕" => radialIndex w K
local notation "𝑯" => Hit x L (p^6) (1/p) w e u K
local notation "𝑶" => Loam.cut p w

variable {G : Momentum → ℝ → ℝ} {f : Site L → ℝ}

def Fits (x p w : ℝ) (f : Site L → ℝ) (G : Momentum → ℝ → ℝ) : Prop :=
  (∀ K, f K ≠ 0 → Loam.cut p w K) ∧
  ∀ ⦃e u K⦄, Hit x L (p^6) (1/p) w e u K → Loam.cut p w K →
    |f K| ≤ 1/x^10 ∧ |f K - G (arc e u.1) u.2| ≤ x^10

theorem kept (h : 𝑯) (hk : 𝑶 K) (hf : Fits x p w f G) :
    |grid e w f u - onChart G e u| ≤ x^6 * envelope 1 u := by
  obtain ⟨hm,he⟩ := hf.2 h hk
  have hx := h.pos
  let R := J (arc e u.1)/J (point e w u)
  have hr : |(R-1)*f K| ≤ x^10 := by
    rw [abs_mul]
    refine (mul_le_mul h.ratio hm (abs_nonneg _) (by positivity)).trans ?_
    rw [show x^390 * (1/x^10) = x^380 by field_simp]
    exact h.mono
  have ht : |u.2| ≤ 2/x := h.strip.trans (by linarith only [h.bound,show 2/x=2*(1/x) by ring])
  refine le_trans ?_ (scaled_envelope h.toSmall ht)
  rw [h.value,onChart,mul_assoc,←mul_sub,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (density_bound h.base)).trans ?_
  rw [show R*f K-G (arc e u.1) u.2 = (R-1)*f K + (f K - G (arc e u.1) u.2) by ring]
  exact (abs_add_le ..).trans (by linarith only [hr,he])

theorem cell (h : Scale x L (p^6) (1/p) w) (hf : Fits x p w f G) (e : Arc)
    (hz : u.1 ∈ Set.Ioo (0:ℝ) 1) :
    |grid e w f u - onChart G e u| ≤ x^6 * envelope 1 u +
      (missing p).indicator (fun v => |onChart G e v|) u := by
  have hn : 0 ≤ (missing p).indicator (fun v => |onChart G e v|) u :=
    Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  by_cases hh : ∃ K, Hit x L (p^6) (1/p) w e u K ∧ Loam.cut p w K
  · obtain ⟨K,hK,hk⟩ := hh
    exact (kept hK hk hf).trans (le_add_of_nonneg_right hn)
  have ho : u ∈ missing p := by
    by_cases hi : Ribbon.inside (p^6) (1/p) u
    · obtain ⟨K,hK⟩ := core_hit h e hz hi
      have hn : ¬p^6*w ≤ height K := fun he => hh ⟨K,hK,hK.support,he⟩
      rw [Balsa.radial h.width,mul_comm (p^6),mul_le_mul_iff_right₀ h.width] at hn
      have hm : x^36 ≤ x := by simpa using h.mono (i:=1) (j:=36)
      have hd := (abs_abs_sub_abs_le ..).trans hK.index
      exact .inr (show |u.2| ≤ 2*p^6 by linarith only [not_le.mp hn,abs_le.mp hd,h.inner,hm,h.pos])
    exact .inl hi
  have hg : grid e w f u = 0 := by
    by_contra ht
    obtain ⟨K,hK⟩ := grid_hit h hz (fun K hk => (hf.1 K hk).1) ht
    have hh' : f K ≠ 0 := fun he => ht (by rw [hK.value,he,mul_zero])
    exact hh ⟨K,hK,hf.1 K hh'⟩
  rw [hg,zero_sub,abs_neg,Set.indicator_of_mem ho]
  exact le_add_of_nonneg_left (by unfold Ribbon.envelope; positivity)

theorem integral_estimate (h : Scale x L (p^6) (1/p) w) (hf : Fits x p w f G)
    (hi : Integrable (onChart G e) chartMeasure) :
    |(∫ u, grid e w f u ∂chartMeasure) - ∫ u, onChart G e u ∂chartMeasure| ≤
      x^6*π + loss p (onChart G e) := by
  have hm := ((envelope_test (show (0:ℝ) < 1 by norm_num)).1.const_mul (x^6))
  have hn := (abs_integrable hi).indicator (measurable p)
  rw [←integral_sub (grid_integrable e h.width f) hi,←Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hm.add hn) ?_).trans_eq ?_
  · filter_upwards [chart_inside] with u hu
    rw [Real.norm_eq_abs]
    exact cell h hf e hu
  · simp only [Pi.add_apply]
    rw [integral_add hm hn,integral_const_mul,(envelope_test (by norm_num : (0:ℝ) < 1)).2,
      Real.sqrt_one,div_one,integral_indicator (measurable p)]
    rfl

theorem compare (h : Scale x L (p^6) (1/p) w) (hf : Fits x p w f G)
    (hi : ∀ e, Integrable (onChart G e) chartMeasure) :
    |normAvg w f - total G| ≤ 8*(x^6*π) + deficit p G := by
  rw [normAvg,coarea h.mesh (fun K hk => (hf.1 K hk).1),Ribbon.total,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun e _ => integral_estimate h hf (hi e)).trans_eq ?_)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  norm_num [deficit,Contour.Arc]

end Cress
end Moat
