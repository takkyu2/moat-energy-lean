module

public import Moat.PairLogDirect

/-! # The third kinetic factor cancels both powers of the resolvent
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace PairLog

open Moat.Atlas Moat.Chords Moat.Shear
variable {L : ℕ} [NeZero L] {k l q P : Site L}
  {r t w u a b e δ s₀ T B D A d α η : ℝ}
local notation "𝑉" => volume L


variable {v m n : Site L} {σ b₀ : ℝ}

variable {E : Type*} [NormedAddCommGroup E] {U : Site L → Site L → E}
    {F : Site L → Site L → Site L → E}

variable [InnerProductSpace ℂ E]

omit [NeZero L] [InnerProductSpace ℂ E] in
theorem inverse_cap (hσ : 0 < σ) (k l v : Site L) :
    0 ≤ sumSq k l v * propagator σ k l v ∧ sumSq k l v * propagator σ k l v ≤ 1 := by
  have hm : 0 < max (σ^2) (sumSq k l v) := (sq_pos_of_pos hσ).trans_le (le_max_left ..)
  rw [propagator,←div_eq_mul_inv]
  exact ⟨div_nonneg (by unfold sumSq;positivity) hm.le,
    (div_le_one hm).mpr (le_max_right ..)⟩

theorem moment (hσ : 0 < σ) (F : Site L → Site L → Site L → E) :
    3*𝑉^2 * total (fun k l v => height k^2*‖coefficient σ F k l v‖^2) ≤
      total (fun k l v => ‖triple F k l v‖^2) := by
  let G := fun k l v => sumSq k l v * propagator σ k l v ^ 2 * ‖triple F k l v‖^2
  have hg : ∀ k l v, G l v k = G k l v := by
    intro k l v
    unfold G
    rw [prop_rotate σ k l v,triple_rotate F k l v]
    unfold sumSq
    ring
  have hv := volume_pos L
  have he : 𝑉^2 * total (fun k l v => height k^2*‖coefficient σ F k l v‖^2) ≤
      total (fun k l v => height k^2*G k l v) := by
    simp only [total,mul_sum]
    refine sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun v _ => ?_
    rw [coefficient,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    have hh : g (momentum k)^2 ≤ sumSq k l v := by
      unfold sumSq height
      rw [sq_abs]
      linarith only [sq_nonneg |g (momentum l)|,sq_nonneg |g (momentum v)|]
    have hd := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh (sq_nonneg (propagator σ k l v)))
        (sq_nonneg ‖triple F k l v‖)) (sq_nonneg (height k))
    unfold G
    refine le_trans ?_ hd
    exact le_of_eq (by field_simp)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  rw [distribute hg]
  refine sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun v _ => ?_
  dsimp only [G]
  obtain ⟨ha,hb⟩ := inverse_cap hσ k l v
  refine le_trans ?_ (mul_le_of_le_one_left (sq_nonneg ‖triple F k l v‖)
    (pow_le_one₀ ha hb (n:=2)))
  exact le_of_eq (by ring)

end PairLog
end Moat
