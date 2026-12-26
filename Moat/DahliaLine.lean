module

public import Moat.DahliaCount

/-! # Resolvent sum on one coordinate and elementary bounds on the displacement denominator
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dahlia
open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.Pane
variable {L N : ℕ} [NeZero L] {k z l q u v : Site L} {i j : ZMod L} {o : Bool}
    {e b θ t x y w a d r h D R : ℝ} {Z : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑲" => Site L
local notation "𝑱" => Axial.Label L
local notation "𝑽" => volume L
set_option maxHeartbeats 700000
set_option exponentiation.threshold 6000

variable {S : Finset (Site L)} {α σ C : ℝ}
open Moat.Aster

theorem line_sum (hw : 0 < w) (hl : 1 ≤ w*L) :
    ∑ j : ZMod L, line w j ≤ 32*L/w := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/w) (by norm_num : (1:ℝ) < 2)
  induction m generalizing w with
  | zero =>
    rw [pow_zero,div_lt_iff₀ hw,one_mul] at hm
    refine (sum_le_sum fun j _ => line_le hw j).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card]
    have hL : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
    field_simp
    linarith only [hm]
  | succ m ih =>
    have h₂ : 0 < 2*w := by positivity
    have h₁ : 1 ≤ (2*w)*L := by linarith only [hl]
    have hh := ih h₂ h₁ (by
      rw [pow_succ,div_lt_iff₀ hw] at hm
      rw [div_lt_iff₀ h₂]
      linarith only [hm])
    refine (sum_le_sum fun j _ => inc hw j).trans ?_
    rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    refine (add_le_add hh (mul_le_mul_of_nonneg_right (count h₂ h₁)
      (by positivity : 0 ≤ (w^2)⁻¹))).trans_eq ?_
    field_simp
    ring

def weight (w : ℝ) (z : 𝑲) := (max (w^2) (gap z 0 ^ 2))⁻¹

omit [NeZero L] in
theorem weight_pos (hw : 0 < w) (z : 𝑲) : 0 < weight w z :=
  inv_pos.mpr ((sq_pos_of_pos hw).trans_le (le_max_left ..))

omit [NeZero L] in
theorem weight_turn (w : ℝ) (o : Bool) (z : 𝑲) : weight w (turn o z) = weight w z := by
  have he : turn o (0:𝑲) = 0 := by cases o <;> rfl
  rw [weight,weight,←turn_gap o z 0,he]

omit [NeZero L] in
theorem close (hw : 0 < w) (z : 𝑲) : weight w z ≤ line w z.2 := by
  have h : |s z.2| ≤ gap z 0 := by
    have he : s (0:ZMod L) = 0 := by simp [s,angle]
    rw [gap,Prod.snd_zero,stepDist,stepDist,he,sub_zero]
    linarith only [abs_nonneg (c z.1-c (0:𝑲).1),abs_nonneg (s z.1-s (0:𝑲).1),abs_nonneg (c z.2-c (0:ZMod L))]
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h₂
  exact inv_anti₀ ((sq_pos_of_pos hw).trans_le (le_max_left ..)) (max_le_max le_rfl h₂)

omit [NeZero L] in
theorem distant (hz : |c z.1| ≤ 1/2) (w : ℝ) : weight w z ≤ 4 := by
  have he : c (0:ZMod L) = 1 := by simp [c,angle]
  have h : 1/2 ≤ gap z 0 := by
    rw [gap,Prod.fst_zero,stepDist,he]
    linarith only [abs_le.mp hz,neg_le_abs (c z.1-1),abs_nonneg (s z.1-s (0:ZMod L)),
      step_nonneg z.2 (0:𝑲).2]
  refine le_trans (inv_anti₀ (by norm_num : (0:ℝ) < (1/2)^2)
    ((pow_le_pow_left₀ (by norm_num) h 2).trans (le_max_right _ _))) ?_
  norm_num

end Dahlia
end Moat
