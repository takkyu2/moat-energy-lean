module

public import Moat.BristleFloor
public import Moat.BristleFrost

/-! # Cost of the exterior repair at very small angles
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

def trace (x a w t b : ℝ) (d : Momentum → ℝ) (p : Site L) :=
  if band x a w p then 0 else rest x a w t b d p
def sheet (x a w t b : ℝ) (d : Momentum → ℝ) (j : Site L) :=
  w * trace x a w t b d (𝑺+j)

local notation "𝓣" => trace x a w t b d

variable (h : Frame x L a w)
include h

theorem trace_near (hn : closeToTip x w (p-𝑺)) :
    𝓣 p^2*reach w p ≤ 5*b^2 * 𝜺 p^2 := by
  rw [trace,ite_eq_right (fun hb => h.hot hb hn),near h hn]
  exact (mul_le_mul_of_nonneg_left (short h p) (sq_nonneg (b*𝜺 p))).trans_eq (by ring)

theorem trace_cold (hd : Tame C d) (hc : C ≤ 1/x) (hp : axis p < a)
    (hn : ¬closeToTip x w (p-𝑺)) :
    𝓣 p^2*reach w p ≤ iceWeight x a w p := by
  have ha := h.ap
  have hr : 0 < reach w p := Loom.radius_pos h.width _
  have hs : p ∈ univ \ PairLog.disk (reach w) (w/x^7) :=
    mem_sdiff.mpr ⟨mem_univ _,fun he => (remote_reach h hn).not_ge (mem_filter.mp he).2⟩
  rw [trace,ite_eq_right (fun hb => hp.not_ge hb.1),iceWeight,ite_eq_left hs,←sq_abs]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    (ice (b:=b) (t:=t) h hd hc hp hn) 2) hr.le).trans_eq (by field_simp)

end Bristle
end Moat
