module

public import Moat.CloudProduct
public import Moat.GuardMixer

/-! # A summable majorant for a product of two translated kernels
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Cloud
open Moat.Chords Moat.Spectral Moat.Across Moat.Aperture Moat.Localized
variable {L : ℕ} [NeZero L] {Z Y : Finset (Site L)} {d t r a b : ℝ}
    {k l q z : Site L} {f g : Site L → ℝ}


theorem strong_K_bound (hZ : Reflects Z) (hY : Reflects Y)
    (hc : frac Y ≤ a * frac Z) (x y : Site L) :
    |K Z Y x y| ≤ a * A Z x y * ‖brick Z x y‖^2 := by
  refine (K_le hZ hY x y).trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_)
  unfold A
  ring

theorem shield (hZ : Reflects Z) (hY : Reflects Y) (hz : 0 < (Z.card:ℝ))
    (hs : Covers Y Z) (ha : 0 ≤ a) (hc : frac Y ≤ a * frac Z) (x : Site L) :
    Guard.Shield (K Z Y x) (fun y => a^3*A Z x y) (M Z) := by
  refine ⟨fun y => mul_nonneg (by positivity) (A_nonneg ..),fun y z => ?_⟩
  rw [abs_of_nonneg (M_nonneg ..)]
  have ht := strong_K_bound hZ hY hc x y
  have hu := K_bound hZ hY hz hc x z
  refine (mul_le_mul ht hu (abs_nonneg _) ((abs_nonneg _).trans ht)).trans ?_
  have he := (local_product hs x y z).trans (mul_le_mul_of_nonneg_right hc (M_nonneg ..))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ a^2*‖brick Z x y‖^2)).trans_eq ?_)
  · exact le_of_eq (by ring)
  unfold A
  ring

theorem axial_sum (hz : 0 < (Z.card:ℝ)) (a : ℝ) (x : Site L) :
    ∑ y, a^3 * A Z x y = a^3 := by rw [←mul_sum,A_sum hz,mul_one]

theorem support_product (hZ : Reflects Z) (hY : Reflects Y) (x y : Site L) :
    (K Z Y x y:ℂ) = brick Z x y * (brick Z x y ^ 3 * kernel Y x y) := by
  rw [kernel_formula hZ hY]
  ring

theorem other_cost (hz : 0 < (Z.card:ℝ)) (x : Site L) (Y : Finset (Site L)) :
    ∑ y, ‖brick Z x y ^ 3 * kernel Y x y‖^2 ≤ frac Y := by
  refine le_trans ?_ (show ∑ y, ‖kernel Y x y‖^2 ≤ frac Y from (kernel_weight Y x).le)
  apply sum_le_sum
  intro y _
  rw [norm_mul,norm_pow]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (brick_le hz x y))) 2

end Cloud
end Moat
