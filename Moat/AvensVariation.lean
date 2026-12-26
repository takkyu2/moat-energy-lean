module

public import Moat.MapleBridge
public import Moat.OliveScreen

/-! # Mean-square variation through a narrow angular frame
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Avens
open Moat.Chords Moat.Spectral Moat.Pane Moat.Axial Moat.Sieve
variable {L : ℕ} [NeZero L] {x y z k m : Site L} {a b d e r s : ℝ}
    {Z W : Finset (Site L)} {σ : Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "𝑲" => Site L
local notation "𝒲" => Axial.window
set_option maxHeartbeats 900000


def variation (Z : Finset 𝑲) (v : 𝑲 → E) :=
  ∑ x, ∑ y, 𝒲 Z x y*‖v y-v x‖^2

theorem packet_total (f : 𝑲 → ℝ) (x : 𝑲) :
    ∑ y, packet f x y = (f 0:ℂ) := by
  have h₁ (y : 𝑲) : plane (0 : 𝑲) y = (L:ℂ)⁻¹ := by simp [plane,phase]
  have h₂ := Screen.packet_plane f x 0
  simp only [h₁,←sum_mul] at h₂
  exact mul_right_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne L))) h₂

theorem spectral (Z : Finset 𝑲) (v : 𝑲 → E) :
    variation Z v = ∑ k, (∑ i, (entry Z i k-entry Z i 0)^2)*‖fourier v k‖^2 := by
  have hh (x : 𝑲) : ∑ y, 𝒲 Z x y*‖v y-v x‖^2 =
      ∑ i, ‖Sieve.smooth (entry Z i) v x-(entry Z i 0:ℂ) • v x‖^2 := by
    rw [←localized]
    simp only [smul_sub,sum_sub_distrib,←sum_smul,packet_total,Sieve.smooth]
  unfold variation
  simp_rw [hh]
  simp only [sum_mul]
  rw [sum_comm]
  conv => rhs;rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←parseval]
  refine sum_congr rfl fun k _ => ?_
  have he :
      fourier (fun x => Sieve.smooth (entry Z i) v x-(entry Z i 0:ℂ) • v x) k =
      ((entry Z i k-entry Z i 0:ℝ):ℂ) • fourier v k := by
    rw [Complex.ofReal_sub,sub_smul,←hat_smooth]
    simp only [fourier,smul_sub,smul_sum,sum_sub_distrib,smul_comm (conj _)]
  rw [he,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem total (hz : Frame r Z) (k : 𝑲) :
    ∑ i, (entry Z i k-entry Z i 0)^2 ≤ 4 := by
  calc
    _ ≤ ∑ i, (2*(entry Z i k)^2+2*(entry Z i 0)^2) := sum_le_sum fun i _ => by
      linarith only [sq_nonneg (entry Z i k+entry Z i 0)]
    _ ≤ 4 := by rw [sum_add_distrib,←mul_sum,←mul_sum,exact_sum hz,exact_sum hz];norm_num

theorem control (hz : Frame r Z) (hd : 0 < d) (hσ : ∀ k, d < gap k 0 → σ k = 0)
    (v : 𝑲 → E) : variation Z v ≤ (10^10*d/r)*(∑ x, ‖v x‖^2) + 4*Olive.tail σ v := by
  rw [spectral,←parseval v,Olive.tail,mul_sum,mul_sum,←sum_add_distrib]
  have hr := hz.1
  refine sum_le_sum fun k _ => ?_
  rw [←mul_assoc (4:ℝ),←add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases h : d < gap k 0
  · rw [hσ k h,sub_zero,one_pow,mul_one]
    exact (total hz k).trans (le_add_of_nonneg_left (by positivity))
  exact (Maple.entries hz k 0).trans (le_add_of_le_of_nonneg
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_not_gt h)
      (by norm_num)) hr.le) (by positivity))

end Avens
end Moat
