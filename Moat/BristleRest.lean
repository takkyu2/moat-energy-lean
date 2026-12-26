module

public import Moat.BristleCenter

/-! # The remaining marginal with an arbitrary fixed inverse repulsion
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

def rest (x a w t b : ℝ) (d : Momentum → ℝ) (p : Site L) :=
  𝑽/w * Barb.outside x (2*a) (1/a) w d p -
    2*(t/w)^2 * Gauge.pick (2*a) (1/a) w Gauge.principal p +
    b * source (2*a) (1/a) w d p

local notation "𝓗" => rest x a w t b d

variable (h : Frame x L a w)
include h

theorem rest_eq (p : Site L) :
    w/𝑽 * 𝓗 p = 𝓤 p - 2 * Plume.pair (2*a) (1/a) w 1 t p +
      b * Plume.force (2*a) (1/a) w 1 1 d p := by
  have hv := volume_pos L
  have hw := h.width
  rw [rest,Plume.pair,Plume.force]
  field_simp

theorem near (hp : closeToTip x w (p-𝑺)) :
    𝓗 p = b * 𝜺 p := by
  have hn : ¬𝓕 p := fun he => h.hot (h.selected he) hp
  rw [rest,Barb.outside,ite_eq_left hp,Gauge.pick,Gauge.trim,ite_eq_right hn,source,
    Pi.add_apply,zed_zero hn]
  ring

theorem away (hd : Tame C d) (hc : C ≤ 1/x) (hp : ¬closeToTip x w (p-𝑺)) :
    𝓗 p = center a w t b p + (2*𝓔 𝓩 p + 2*turn a w d p) := by
  have hv := volume_pos L
  have hw := h.width
  have he : 𝜺 p = 0 := by_contra fun hn => hp (end_local h.toScale (hd.mono hc) hn)
  rw [rest,Barb.outside,ite_eq_right hp,outer_row he,source,Pi.add_apply,he,center]
  field_simp
  ring

theorem remote (hd : Tame C d) (hc : C ≤ 1/x) (hp : ¬closeToTip x w (p-𝑺))
    (hb : ¬band x a w p) :
    𝓗 p = 2*𝓔 𝓩 p + 2*turn a w d p := by
  rw [away h hd hc hp,center_zero (fun he => hb (h.selected he)),zero_add]

end Bristle
end Moat
