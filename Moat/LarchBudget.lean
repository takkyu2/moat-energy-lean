module

public import Moat.LarchControl

/-! # Explicit scale dependence of the simultaneous trimer errors
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Larch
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
open Bristle
variable {Z : ℝ} {U T : Duet.Kernel L} {f g : Site L → ℝ}
local notation "𝑲" => Barb.kernel (2*a) (1/a) w d
local notation "𝑹" => Barb.reference (2*a) (1/a) w d
local notation "𝑷" => Plume.pair (2*a) (1/a) w 1 t
local notation "𝑭" => Plume.force (2*a) (1/a) w 1 1 d
local notation "𝒆" => Feather.row w (Feather.entry x (2*a) (1/a) w d)
local notation "𝒔" => Bristle.sheet x a w t b d
local notation "𝓗" => rest x a w t b d
local notation "𝓠" => probability x a w
local notation "𝑾" => Bristle.star (L:=L) x a w 𝓠 𝓗
local notation "𝑨" => Loom.repair (L:=L) w β Z (𝒆 + 𝒔)
local notation "𝒉" => |(t/w)^2/2-log (1/w)| ≤ 1
local notation "𝑻" => kernel x a w t b β Z d
local notation "𝑼" => repair x a w t b β Z d
local notation "𝑬" => Feather.error L x (2*a) (1/a) w d
local notation "𝑰" => indexCost b C a
local notation "𝑵" => Loom.norm (L:=L) w (𝒆+𝒔)
local notation "𝑪" => TripleSquare.weight 𝑺 (Loom.tariff w)
local notation "𝑮" => TripleSquare.weight 𝑺 𝑫

theorem multiplier_pos (hZ : 0 < Z) : 0 < multiplier Z := by
  unfold multiplier;positivity

set_option maxHeartbeats 800000 in
theorem bound (h : Frame x L a w) (hs : Loom.Space L w β Z)
    (hd : Tame C d) (hc : C ≤ 1/x) (ht : |(t/w)^2/2-log (1/w)| ≤ 1) :
    error L x a w t b β Z d ≤
      (multiplier Z * 𝑬 + extra x a w b C Z)*w^3 := by
  have hn := norm (t:=t) (b:=b) h hd hc
  have hg := gap (t:=t) (b:=b) (β:=β) (Z:=Z) h hd hc
  have h₁ := tariff (b:=b) h hs hd hc ht
  have h₂ := absolute (b:=b) h hs hd hc ht
  have h₃ := contact (b:=b) h hs hd hc ht
  have hh := mul_le_mul_of_nonneg_left hn (show 0 ≤ 810*Z^8+4474560*Z^6 by positivity)
  unfold error extra multiplier
  dsimp only
  refine le_trans (add_le_add (add_le_add (add_le_add hg h₃) h₁) h₂) ?_
  have hm := mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ 2 by norm_num)
  linear_combination hh + hm

def allowance (x a b C Z : ℝ) :=
  221184*C^6*(48128000*a) +
    (multiplier Z*shelter b C + 10*(500000000*factor b C^2))*(x/a^8) +
    144*(500000000*factor b C^2)*(budget a^3/log (1/x))

omit [NeZero L] in
theorem index_estimate (h : Frame x L a w) :
    (2*x+8*w/a)*𝑰 ≤ 10*(500000000*factor b C^2)*(x/a^8) := by
  have hx := h.pos
  have hw := h.width
  have ha := h.ap
  have hu : a ≤ 1 := by linarith only [h.small]
  have hl := zero_lt_one.trans_le h.budget
  have hr : 8*w/a ≤ 8*x := by
    rw [div_le_iff₀ ha,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.high.trans ((h.mono (i:=2)).trans
      ((sq x).trans_le (mul_le_mul_of_nonneg_left h.ax hx.le)))) (by norm_num)
  have he : budget a^3 ≤ 1/a^8 := by
    refine (pow_le_pow_left₀ hl.le (cheap h) 3).trans ?_
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one ha.le hu (by decide))
  have ht : 0 ≤ 500000000*factor b C^2 := by positivity
  rw [indexCost]
  exact (mul_le_mul (show 2*x+8*w/a ≤ 10*x by linarith only [hr])
    (mul_le_mul_of_nonneg_left he ht) (by positivity) (by positivity)).trans_eq (by ring)

theorem estimate (h : Frame x L a w) (hs : Loom.Space L w β Z)
    (hd : Tame C d) (hc : C ≤ 1/x) (ht : |(t/w)^2/2-log (1/w)| ≤ 1) :
    error L x a w t b β Z d ≤
      (multiplier Z * 𝑬 + allowance x a b C Z)*w^3 := by
  refine (bound h hs hd hc ht).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl ?_) (pow_nonneg h.width.le _))
  have he : wasteBound (2*a) (1/a) = 48128000*a := by rw [wasteBound,one_div,div_inv_eq_mul];ring
  rw [extra,he,allowance]
  have hi := index_estimate (C:=C) (b:=b) h
  unfold indexCost at *
  linear_combination hi

end Larch
end Moat
