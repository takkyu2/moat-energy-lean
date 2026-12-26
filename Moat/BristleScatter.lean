module

public import Moat.BristleWeighted

/-! # An explicit high pair with a logarithmically small rate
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

def probability (x a w : ℝ) (p k : Site L) :=
  Scatter.prob (10/a) (1/x*w) (x^50) (x^10) p k

theorem cauchy : (1:ℝ)/2*π ≤ ∫ t in Atlas.cut 4, Atlas.profile t := by
  simpa [LogShell.ratio,show (1:ℝ)+1=2 by norm_num] using LogShell.cut_rate (le_refl (1:ℝ))

variable (h : Frame x L a w)
include h

omit [NeZero L] in
theorem wide_log : 10 ≤ log (1/x) := by
  have hx := h.pos
  have he : (2:ℝ)^20 ≤ 1/x := by
    rw [le_div_iff₀ hx];linarith only [h.size]
  have ht := log_le_log (by positivity) he
  rw [log_pow] at ht
  have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
  rw [one_div,log_inv] at hl
  norm_num at ht hl ⊢
  linarith only [ht,hl]

omit [NeZero L] in
theorem span_log : 1/2*(32*log (1/x)) ≤ 2*log (x^10/(4*x^50)) := by
  have hx := h.pos
  have ht := wide_log h
  rw [one_div,log_inv] at ht
  rw [one_div x,log_inv,log_div (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_pow,log_pow]
  norm_num
  linarith only [ht,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

omit [NeZero L] in
theorem pi_log : 4*π ≤ (1/2)^4*(32*log (1/x)) := by
  linarith only [wide_log h,pi_lt_four]

omit [NeZero L] in
theorem window_range :
    Scatter.Range L (1/2) 4 a (10/a) (1/100) (1/x*w) (x^50) (x^10) := by
  have hx := h.pos
  have hw := h.width
  have ha := h.ap
  have hh : x^2 ≤ a^2 := pow_le_pow_left₀ hx.le h.ax 2
  refine ⟨h.box,by norm_num,by norm_num,by norm_num,ha,by linarith only [h.small],
    (one_le_div ha).mpr (by linarith only [h.small]),?_,
    by norm_num,by norm_num,by norm_num,by norm_num,by positivity,?_,?_,?_,h.drop,?_,?_⟩
  · rw [div_mul_cancel₀ _ ha.ne'];norm_num
  · refine (h.wide h.lower).extent.trans ?_
    linarith only [h.drop (i:=50) (j:=799) (C:=100)]
  · linarith only [h.fine,h.drop (i:=50) (j:=840) (C:=2)]
  · linarith only [h.fine,h.drop (i:=50) (j:=840) (C:=200)]
  · field_simp
    linarith only [hh,h.drop (i:=2) (j:=10) (C:=40)]
  field_simp
  linarith only [hh,h.drop (i:=2) (j:=10) (C:=20000)]

end Bristle
end Moat
