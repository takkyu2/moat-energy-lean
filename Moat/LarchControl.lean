module

public import Moat.LarchKernel
public import Moat.LarchNorms

/-! # A single norm controlling deviations from the exact dual and the row target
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

def error (L : ℕ) [NeZero L] (x a w t b β Z₀ : ℝ) (d : Momentum → ℝ) :=
  let T : Duet.Kernel L := kernel x a w t b β Z₀ d
  let U : Duet.Kernel L := repair x a w t b β Z₀ d
  TripleSquare.weight (Duet.tip L) (TripleSquare.dispersion (Tiles.mass w))
      (T - Barb.reference (2*a) (1/a) w d) +
    Duet.first (defect a w t b d T) +
    TripleSquare.weight (Duet.tip L) (Loom.tariff w) U +
    w*Duet.first (Moss.absolute U)

def multiplier (Z : ℝ) := 1620*Z^8 + 8949120*Z^6

def extra (x a w b C Z : ℝ) :=
  221184*C^6*wasteBound (2*a) (1/a) +
    multiplier Z*shelter b C*(x/a^8) +
    (144/log (1/x)+2*x+8*w/a)*indexCost b C a

variable (h : Frame x L a w) (hs : Loom.Space L w β Z)
    (hd : Tame C d) (hc : C ≤ 1/x) (ht : |(t/w)^2/2-log (1/w)| ≤ 1)
include h hd hc

theorem norm :
    Loom.norm w (𝒆+𝒔 : Site L → ℝ) ≤ 2*(𝑬+shelter b C*(x/a^8))*w^3 := by
  refine (sum_norm h.width _ _).trans ?_
  rw [Loom.norm_eq h.width]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (exterior h hd hc)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by rw [Feather.error];ring)

theorem gap : 𝑮 (𝑻-𝑹) ≤
    2*(110592*C^6*wasteBound (2*a) (1/a)*w^3 + 𝑪 𝑼) := by
  rw [kernel,sub_right_comm]
  exact (Barb.join _ _ (kinetic_pos w) _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (Barb.estimate h.box h.toScale hd hc) (Barb.included _ _)) (by norm_num))

include hs ht

theorem tariff : 𝑪 𝑼 ≤ 2*(135*Z^8 * 𝑵 + 24*𝑰/log (1/x)*w^3) :=
  (sum_weight _ (Loom.tariff_nonneg w) _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hs.tariff _) (Bristle.cost h hd hc ht)) (by norm_num))

theorem absolute : w*Duet.first (Moss.absolute (repair (L:=L) x a w t b β Z d)) ≤
    2*(1500000*Z^6 * 𝑵 + w*(4*𝑰/a*w^3)) := by
  refine (mul_le_mul_of_nonneg_left (sum_absolute 𝑨 𝑾) h.width.le).trans ?_
  rw [mul_left_comm,mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (hs.absolute _)
    (mul_le_mul_of_nonneg_left (Bristle.absolute h hd hc ht) h.width.le)) (by norm_num)

theorem contact : Duet.first (defect a w t b d (kernel (L:=L) x a w t b β Z d)) ≤
    2*(737280*Z^6 * 𝑵 + x*𝑰*w^3) := by
  have he : defect a w t b d (kernel (L:=L) x a w t b β Z d) =
      -(Loom.side w β Z (𝒆+𝒔) + Bristle.side x a w 𝓠 𝓗) :=
    funext (account h hs (hd.mono hc))
  have hh (f : Site L → ℝ) : Duet.first (-f) = Duet.first f := by
    simp only [Duet.first,Pi.neg_apply,neg_sq]
  rw [he,hh]
  exact (Loom.first_pair _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hs.side _) (other_rows h hd hc ht)) (by norm_num))

end Larch
end Moat
