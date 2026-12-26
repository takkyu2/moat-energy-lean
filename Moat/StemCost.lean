module

public import Moat.StemModes
public import Moat.RayLoad

/-! # Sharp direct cost after averaging and the joint axial quota
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Stem

open Moat.Chords Moat.Mirror Moat.Spectral
variable {L : ℕ} [NeZero L] {I J E : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {k q p z : Site L} {r t w a b e δ σ α d B D : ℝ}
  {H : J → Site L → ℝ} {V : J → Mirror.Test I L} {T : Skein.Input L J E}
  {χ f μ : Site L → ℝ} {ψ : Wave (Site L)}
local notation "𝑉" => volume L

theorem flat {x : ℝ} (hx : |x| ≤ 1) : x^2 ≤ 1 := by
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hx 2

theorem row (ha : 0 ≤ a) (hχ : ∀ p, |χ p| ≤ 1) (hf : ∀ p, |f p| ≤ 1)
    (hw : ∀ k, f k ≠ 0 → height k ≤ w) (H : J → Site L → ℝ) (T : Skein.Input L J E)
    (k : Site L) :
    ∑ p, (1+a*height k^2)*‖front χ f H T k p‖^2 ≤
      (1+a*w^2)/𝑉 * ∑ y, ‖blend H T k y‖^2 := by
  have hv := volume_pos L
  rw [←parseval,←Equiv.sum_comp (Equiv.addLeft k) (fun p => ‖fourier (blend H T k) p‖^2),
    mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [norm,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hv.le
  by_cases hk : f k = 0
  · simp only [hk,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul]
    positivity
  have h : height k^2 ≤ w^2 := pow_le_pow_left₀ (abs_nonneg _) (hw k hk) _
  have hl : χ (k+p)^2 * f k^2 * f p^2 ≤ 1 := by
    calc
      χ (k+p)^2 * f k^2 * f p^2 ≤ (1:ℝ)*1*1 := by gcongr <;> apply flat <;> first | apply hχ | apply hf
      _ = 1 := by ring
  exact (mul_le_of_le_one_right (by positivity) hl).trans
    (by gcongr)

theorem direct_price (ha : 0 ≤ a) (hχ : ∀ p, |χ p| ≤ 1) (hf : ∀ p, |f p| ≤ 1)
    (hw : ∀ k, f k ≠ 0 → height k ≤ w) (r : ℝ) (H : J → Site L → ℝ)
    (V : J → Mirror.Test I L) (ψ : Wave (Site L)) :
    Skein.directPrice a (front χ f H (input r V ψ)) ≤ (1+a*w^2)/𝑉 * Ray.loadSq r H V ψ := by
  rw [Skein.directPrice,Ray.loadSq,mul_sum]
  exact sum_le_sum fun k _ => row ha hχ hf hw H (input r V ψ) k

theorem area_mean (hp : ∀ t, 0 ≤ μ t) (hm : ∑ t, μ t = 1)
    (H : J → Site L → ℝ) (j : J) : area (mean μ H j) ≤ area (H j) := by
  rw [area,area]
  simp only [mean]
  refine (sum_le_sum fun k _ => Ray.mean_sq hp hm (fun t => H j (k+t))).trans_eq ?_
  rw [sum_comm]
  have he (t : Site L) : ∑ k, μ t * H j (k+t)^2 = μ t * ∑ k, H j k^2 := by
    rw [←mul_sum]
    exact congrArg (μ t * ·) (Equiv.sum_comp (Equiv.addRight t) (fun k => H j k^2))
  simp only [he,←sum_mul,hm,one_mul]

theorem direct_bound (ha : 0 ≤ a) (hχ : ∀ p, |χ p| ≤ 1) (hf : ∀ p, |f p| ≤ 1)
    (hw : ∀ k, f k ≠ 0 → height k ≤ w) (hp : ∀ t, 0 ≤ μ t) (hm : ∑ t, μ t = 1)
    (ht : ∀ x, Ray.aligned (fun i => V i x (record I r ψ))) (hh : ∀ i, area (H i) ≤ B) :
    Skein.directPrice a (front χ f (mean μ H) (input r V ψ)) ≤
      (1+a*w^2)/𝑉 * (B * Ray.quota r V ψ) := by
  have hv := volume_pos L
  exact (direct_price ha hχ hf hw r (mean μ H) V ψ).trans
    (mul_le_mul_of_nonneg_left (Ray.split_load ht (fun i => (area_mean hp hm H i).trans (hh i)))
      (by positivity))

end Stem
end Moat
