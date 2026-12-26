module

public import Moat.HazelBuild

/-! # Additive losses for mixing two axes and for the wrong total momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Hazel
open Moat.Chords Moat.Mirror Moat.Skein
variable {L : ℕ} [NeZero L] {I J E : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {w s t a b c d B : ℝ} {k p P : Site L} {χ f μ : Site L → ℝ}
  {H : J → Site L → ℝ} {T : Skein.Input L J E}
local notation "𝑉" => volume L
local notation "𝒈" => (fun k : Site L => g (momentum k))


open Moat.Spectral

def axis (H : J → Site L → ℝ) (v : J → E) :=
  ∑ i, ∑ j, (area (H i - H j)/2) * (⟪v i,v j⟫_ℂ).re

theorem axis_nonneg (H : J → Site L → ℝ) {v : J → E} (hv : Ray.aligned v) : 0 ≤ axis H v :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg
    (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)) (hv i j)

theorem axial (v : J → E) (hv : Ray.aligned v) (hh : ∀ i, area (H i) ≤ B) :
    (∑ k, ‖∑ i, (H i k:ℂ) • v i‖^2) + axis H v ≤ B * ‖∑ i, v i‖^2 := by
  have he (k : Site L) := Ray.row_sq v (fun i => H i k)
  simp_rw [he]
  rw [axis,sum_comm,←inner_norm_sq,sum_inner]
  simp only [inner_sum,Complex.re_sum,mul_sum]
  rw [←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm,←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [←sum_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (hv i j)
  have hd : 2*(∑ k, H i k * H j k) + area (H i-H j) = area (H i) + area (H j) := by
    rw [area,area,area,mul_sum,←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [Pi.sub_apply];ring
  linarith only [hd,hh i,hh j]

def loss (w : ℝ) (H : J → Site L → ℝ) (T : Skein.Input L J E) :=
  gap w H T/2 + ∑ y, axis H (T y)

theorem loss_lower (hw : 0 < w) (H : J → Site L → ℝ) (hu : ∀ y, Ray.aligned (T y)) :
    gap w H T/2 ≤ loss w H T ∧ ∑ y, axis H (T y) ≤ loss w H T :=
  ⟨le_add_of_nonneg_right (sum_nonneg fun y _ => axis_nonneg H (hu y)),
    le_add_of_nonneg_left (div_nonneg (gap_nonneg hw ..) (by norm_num))⟩

theorem sharp (ha : 0 ≤ a) (hw : 0 < w) (hχ : ∀ p, |χ p| ≤ 1) (hf : ∀ p, |f p| ≤ 1)
    (hc : ∀ k, f k ≠ 0 → height k ≤ c) (hp : ∀ p, 0 ≤ μ p) (hm : ∑ p, μ p = 1)
    {r : ℝ} {U : J → Mirror.Test I L} {ψ : Wave (Site L)}
    (hu : ∀ x, Ray.aligned (fun i => U i x (record I r ψ))) (hh : ∀ i, area (H i) ≤ B) :
    Skein.directPrice a (test w χ f (Stem.mean μ H) (Stem.input r U ψ)) ≤
      (1+a*c^2)/𝑉 * (B * Ray.quota r U ψ - loss w (Stem.mean μ H) (Stem.input r U ψ)) := by
  let T := Stem.input r U ψ
  let M := Stem.mean μ H
  have hv := volume_pos L
  have hl : (∑ k, ∑ y, ‖Stem.blend M T k y‖^2) + (∑ y, axis M (T y)) ≤ B*Ray.quota r U ψ := by
    rw [Ray.quota,sum_comm,←sum_add_distrib,mul_sum]
    exact sum_le_sum fun y _ => axial (T y) (hu y) (fun i => (Stem.area_mean hp hm H i).trans (hh i))
  have h₁ := price ha hw hχ hf hc M T
  change Skein.directPrice a (test w χ f M T) ≤ (1+a*c^2)/𝑉 * (B*Ray.quota r U ψ-loss w M T)
  unfold loss
  linarith only [h₁,mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (1+a*c^2)/𝑉)]

end Hazel
end Moat
