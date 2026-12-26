module

public import Moat.CottonWeight
public import Moat.CottonScalar

/-! # Stability of the regularized cyclic weight under a change of both columns
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cotton
open Moat.Chords Moat.PairLog
variable {L : ℕ} [NeZero L] {k u v l q P : Site L}
    {r w a b c σ t τ e δ α B D C R M n : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V W Z : Site L → Site L → E} {F G H I J : Site L → Site L → Site L → E}
    {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)
local notation "𝑲" => Site L
local notation "𝒑" => propagator σ k u v
local notation "𝒔" => sumSq k u v
set_option maxHeartbeats 800000

omit [NeZero L] in
theorem cap (hσ : 0 < σ) (hσ' : σ ≤ 1) (k u v : 𝑲) :
    1 ≤ 27*propagator σ k u v := by
  have hm : 0 < max (σ^2) (sumSq k u v) := (sq_pos_of_pos hσ).trans_le (le_max_left ..)
  rw [propagator,←div_eq_mul_inv,one_le_div hm]
  refine max_le ((pow_le_one₀ hσ.le hσ').trans (by norm_num)) ?_
  have h (l : 𝑲) := pow_le_pow_left₀ (height_nonneg l) (Fringe.below l) 2
  unfold sumSq
  linarith only [h k,h u,h v]

theorem more (ht : 0 < τ) (ha : 0 ≤ a) (hp : 1 ≤ 27*b) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (g h : E) : a*c*change g h ≤
      a*(1+1/τ)*‖g‖^2 + 27*a*τ*(b*‖h‖^2) := by
  have hh := young (by positivity : 0 < 1/τ) g h
  rw [one_div_one_div] at hh
  have he : change g h ≤ (1+1/τ)*‖g‖^2 + τ*‖h‖^2 := by
    unfold change;linarith only [hh]
  have hm := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ a*c)).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha hc') (by positivity))
  have hu := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ a*τ*‖h‖^2)
  linarith only [hm,hu]

end Cotton
end Moat
