module

public import Moat.BristleRest

/-! # The residual on the enlarged tube costs at most a cubic logarithm
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bristle
open Contour Chords Fiber Ribbon Offset Tiles
open Shear hiding Arc
open LZ
variable {L : ℕ} [NeZero L] {i j p q k l : Site L}
    {x a w s t r δ b u m A β V : ℝ} {d : Momentum → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
local notation "𝑫" => TripleSquare.dispersion (Tiles.mass w)
local notation "𝓖" => TripleSquare.legs 𝑺 𝑫
local notation "𝓩" => Gauge.zed (2*a) (1/a) w
set_option exponentiation.threshold 5000

local notation "𝜺" => endpointAt w d
local notation "𝓡" => TripleSquare.resolvent 𝑺 𝑫
local notation "𝓔" => TripleSquare.exchange 𝑺 𝑫
local notation "𝓟" => Gauge.pick (2*a) (1/a) w Gauge.principal
local notation "𝓕" => Far (2*a) (1/a) w
variable {C : ℝ}
local notation "𝓢" => source (2*a) (1/a) w d
local notation "𝓤" => Barb.outside x (2*a) (1/a) w d
local notation "𝓗" => rest x a w t b d

def factor (b C : ℝ) := fee b + (2*10^56 + 73728*C^5)
def indexCost (b C a : ℝ) := 500000000*factor b C^2*budget a^3

theorem index_pos (h : Frame x L a w) (b C : ℝ) : 0 ≤ indexCost b C a := by
  have := zero_lt_one.trans_le h.budget
  unfold indexCost;positivity

variable (h : Frame x L a w)
include h

theorem area :
    ((selected x a w L).card:ℝ) ≤ 6400*(1/x*w)*𝑽 := by
  have h₀ : 1 ≤ (8:ℝ)*L := by
    have : (1:ℝ) ≤ L := by exact_mod_cast (NeZero.one_le : 1 ≤ L)
    linarith
  have hm := Track.ball_shell (mul_pos (h.wide h.lower).range h.width)
    (enough_band (h.wide h.lower)) (by norm_num : (0:ℝ) < 8) h₀ (0:Site L)
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans (hm.trans_eq (by ring))
  intro p hp
  exact mem_filter.mpr ⟨mem_shell.mpr (mem_filter.mp hp).2.2,global_gap ..⟩

variable (hd : Tame C d) (hc : C ≤ 1/x) (ht : |(t/w)^2/2-log (1/w)| ≤ 1)
include hd hc ht

theorem inside (hp : band x a w p) :
    |𝓗 p| ≤ factor b C * major a w p := by
  rw [away h hd hc (h.hot hp),factor,add_mul]
  exact (abs_add_le ..).trans (add_le_add (diagonal h hp.1 ht)
    (two_wings h hd hc (h.sector hp)))

theorem weighted :
    ∑ p ∈ selected x a w L, axis p * (𝓗 p)^2 ≤ indexCost b C a*w*𝑽 :=
  bill h (fun _ hp => inside h hd hc ht hp)

theorem unweighted :
    ∑ p ∈ selected x a w L, (𝓗 p)^2 ≤ indexCost b C a*w*𝑽/a := by
  rw [le_div_iff₀ h.ap,mul_comm,Finset.mul_sum]
  refine (sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
    (show a ≤ axis p from (mem_filter.mp hp).2.1) (sq_nonneg _)).trans (weighted h hd hc ht)

end Bristle
end Moat
