module

public import Moat.RibbonError

/-! # Uniform discarded mass of a resolvent at both ends and in the radial tail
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

open Chords
open Shear hiding Arc
open Drift hiding step
variable {u : ℝ × ℝ} {q k : Momentum} {a b r : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

def minor (G : Momentum → ℝ → ℝ) :=
  ∀ ⦃q⦄, 0 < cost q → ∀ t, |G q t| ≤ 1/(t^2 + cost q)

def omitted (α B : ℝ) (e : Arc) (G : Momentum → ℝ → ℝ) :=
  (outside α B).indicator (fun v => |onChart G e v|)

theorem omitted_le (hg : minor G) (e : Arc) (α B : ℝ) (hz : z ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    omitted α B e G (z,t) ≤ Contour.density z * (1/(t^2+cost (arc e z))) := by
  have hc := cost_inside e z hz
  have hd := density_pos hz
  by_cases h : (z,t) ∈ outside α B
  · rw [omitted,Set.indicator_of_mem h,onChart,abs_mul,abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left (hg hc _) hd.le
  rw [omitted,Set.indicator_of_notMem h]
  positivity

theorem discarded_angular (hg : minor G) (e : Arc) (α B : ℝ) (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    (∫ t, omitted α B e G (z,t)) ≤ 2*π := by
  have hc := cost_inside e z hz
  have hd := density_pos hz
  have hs := sqrt_pos.mpr hc
  by_cases hi : Integrable (fun t => omitted α B e G (z,t))
  · refine (integral_mono hi ((resolvent_integrable hc).const_mul (Contour.density z))
      (omitted_le hg e α B hz)).trans ?_
    rw [integral_const_mul,resolvent_integral hc,←mul_div_assoc,div_le_iff₀ hs,mul_right_comm 2]
    have hh : z/2 ≤ √(cost (arc e z)) := le_sqrt_of_sq_le (by
      linarith only [(angles e hz).2,J_le_cost (arc e z),sq_nonneg z])
    exact mul_le_mul_of_nonneg_right (by linarith only [density_le_z hz,hh]) pi_pos.le
  rw [integral_undef hi]
  positivity

theorem omitted_far (hg : minor G) (e : Arc) (hB : 0 < B)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (ha : 4*α ≤ z^2) (t : ℝ) :
    omitted α B e G (z,t) ≤ 2 * (1/(t^2+(B/2)^2)) := by
  by_cases h : (z,t) ∈ outside α B
  · have ht : B/2 < |t| := lt_of_not_ge fun hh => h ⟨ha,hh⟩
    have hc := cost_inside e z hz
    refine (omitted_le hg e α B hz t).trans ?_
    refine (mul_le_of_le_one_left (by positivity : 0 ≤ 1/(t^2+cost (arc e z)))
      ((density_le_z hz).trans hz.2.le)).trans ?_
    have hm := pow_le_pow_left₀ (by positivity) ht.le 2
    rw [sq_abs] at hm
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hm,hc]
  rw [omitted,Set.indicator_of_notMem h]
  positivity

theorem discarded_far (hg : minor G) (e : Arc) (hB : 0 < B)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (ha : 4*α ≤ z^2) :
    (∫ t, omitted α B e G (z,t)) ≤ 4*π/B := by
  have hc : 0 < (B/2)^2 := by positivity
  by_cases hi : Integrable (fun t => omitted α B e G (z,t))
  · refine (integral_mono hi ((resolvent_integrable hc).const_mul 2)
      (omitted_far hg e hB hz ha)).trans_eq ?_
    rw [integral_const_mul,resolvent_integral hc,Real.sqrt_sq (by positivity)]
    ring
  rw [integral_undef hi]
  positivity

end Ribbon
end Moat
