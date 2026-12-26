module

public import Moat.ArcFillRow

/-! # Suppressing the repaired weighted norm by the ratio of widths
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace ArcFill
open FourLeg Slice Chords
variable {Z D β ρ : ℝ}
variable {L : ℕ} [NeZero L] {Q P k l p q x y z u : Site L}
    {t a b c d ε C H r w h : ℝ} {T U : Duet.Kernel L} {f g : Site L → ℝ}
    {A B F G W : Array4 L ℝ} {s : Finset (Site L)}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
theorem row_sq (hh : 0 < h) (hc : 0 ≤ C)
    (hs : ∀ k p, line Q A k p ≠ 0 → h ≤ f k ∧ ∑ q, T k q^2 ≤ Z^2/𝑽/f k)
    (he : ∀ k p, line Q A k p^2 ≤ C*𝑽 * ∑ q, A k (rest Q q k p) p q^2)
    (k p : Site L) :
    (∑ q, f k^2 * fill Q A T k (rest Q q k p) p q ^ 2) ≤
      C*Z^2/h * ∑ q, f k^2 * A k (rest Q q k p) p q ^ 2 := by
  have hv := volume_pos L
  simp only [fill,mul_pow,←mul_sum]
  by_cases hz : line Q A k p = 0
  · rw [hz,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero];positivity
  obtain ⟨hk,hu⟩ := hs k p hz
  have hp := hh.trans_le hk
  have ht := hu.trans (div_le_div_of_nonneg_left (by positivity) hh hk)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (he k p) ht (by positivity)
    (by positivity)) (sq_nonneg (f k))).trans_eq ?_
  field_simp

theorem radial (hh : 0 < h) (hc : 0 ≤ C)
    (hf : ∀ k p, line Q A k p ≠ 0 → h ≤ f k ∧ ∑ q, T k q^2 ≤ Z^2/𝑽/f k)
    (hA : ∀ k l p q, k+l+p+q = Q → A k l p q ≠ 0 → q ∈ s)
    (hs : (s.card:ℝ) ≤ C*𝑽) :
    Slice.radial Q f (fill Q A T) ≤ C*Z^2/h * Slice.radial Q f A := by
  have hv := volume_pos L
  rw [radial_back,radial_back,mul_left_comm (C*Z^2/h)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun k _ => row_sq hh hc hf (estimate hA hs) k p

end ArcFill
end Moat
