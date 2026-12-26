module

public import Moat.GinkgoSeparate
public import Moat.GinkgoProp
public import Moat.LimeArc

/-! # The price for a second small leg is confined to the radial collar
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ginkgo
open Moat.Mirror Moat.Spectral Moat.Skein Moat.Aegis
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {k u l p v P : Site L} {r a σ : ℝ} {S : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑿" => Wave (Space I (Site L))
local notation "𝑽" => volume L
local notation "𝑲" => Site L

open Moat.Chords
variable {B G : Site L → Site L → Site L → Site L → E}
    {F : Site L → Site L → Site L → Site L → ℝ}
set_option maxHeartbeats 800000

variable {f g : Site L → ℝ}
variable {T : ℝ} {m : Site L → Site L → ℝ}
    {U : Site L → Site L → Site L → E}


omit [NeZero L] in
theorem collar (ht : 0 < T) (l : 𝑲) (hl : height l ≤ T) :
    1 ≤ 4*Track.weight T l := by
  have hp := height_nonneg l
  have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/2 by norm_num)
    (show 1/2 ≤ T/(T+height l) from (le_div_iff₀ (by positivity)).mpr (by linarith)) 2
  unfold Track.weight
  linarith only [hh]

omit [NeZero L] in
theorem fringe_le (ht : 0 < T) (l v : 𝑲) :
    fringe T l v ≤ 1+32*(Track.weight T l+Track.weight T v) := by
  have hl := Track.weight_pos T l
  have hv := Track.weight_pos T v
  rw [fringe]
  split
  next h =>
    rcases h with h|h
    · linarith only [collar ht l h,hv]
    linarith only [collar ht v h,hl]
  linarith only [hl,hv]

omit [NeZero L] in
theorem reduce (hσ : 0 < σ) (k u l v : 𝑲) :
    prop σ k u l v ≤ PairLog.propagator σ l v u := by
  unfold prop PairLog.propagator
  have hp := (sq_pos_of_pos hσ).trans_le (le_max_left (σ^2) (PairLog.sumSq l v u))
  rw [←one_div,←one_div]
  refine one_div_le_one_div_of_le hp (max_le_max le_rfl ?_)
  unfold PairLog.sumSq square
  linarith only [sq_nonneg (height k)]

omit [NeZero L] in
theorem collar_price (ht : 0 < T) (ha : 0 ≤ a) (hσ : 0 < σ) (k u l v : 𝑲) :
    (prop σ k u l v + a)*fringe T l v ≤
      PairLog.propagator σ l v u + 32*(PairLog.tax T u*Track.weight T l*PairLog.propagator σ l v u +
        PairLog.tax T u*Track.weight T v*PairLog.propagator σ l v u)+9*a := by
  have hf : fringe T l v ≤ 9 := by unfold fringe;split <;> norm_num
  have h₀ : 0 ≤ fringe T l v := by unfold fringe;split <;> norm_num
  have hp := (prop_pos hσ k u l v).le.trans (reduce hσ k u l v)
  have hw := add_nonneg (Track.weight_pos T l) (Track.weight_pos T v)
  linarith only [mul_le_mul_of_nonneg_right (reduce hσ k u l v) h₀,
    mul_le_mul_of_nonneg_left (fringe_le ht l v) hp,
    mul_le_mul_of_nonneg_right (PairLog.tax_one ht u) (mul_nonneg hw hp),
    mul_le_mul_of_nonneg_right hf ha]

end Ginkgo
end Moat
