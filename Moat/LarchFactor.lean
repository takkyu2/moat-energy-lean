module

public import Moat.LarchControl

/-! # Restoring the physical normalization in both trimer squares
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
variable {v A : ℝ}
local notation "𝕗" => Plume.pair (2*a) (1/a) w A t
local notation "𝕪" => Plume.force (2*a) (1/a) w A t d
local notation "𝕋" => ((A*t) • 𝑻)
local notation "𝔻" => TripleSquare.dual 𝑺 𝑫 𝕪

omit [NeZero L] in
theorem scalar (A : ℝ) (h : Duet.Full 𝑺 T) : Duet.Full 𝑺 (A • T) := by
  constructor <;> intro p q <;> simp only [Pi.smul_apply,smul_eq_mul]
  · rw [h.1 p q]
  rw [h.2 p q]

theorem weight_scale (A : ℝ) (f : Site L → ℝ) (T : Duet.Kernel L) :
    TripleSquare.weight 𝑺 f (A • T) = A^2 * TripleSquare.weight 𝑺 f T := by
  simp only [TripleSquare.weight,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum]
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring

theorem first_scale (A : ℝ) (f : Site L → ℝ) :
    Duet.first (A • f) = A^2 * Duet.first f := by
  simp only [Duet.first,Pi.smul_apply,smul_eq_mul,mul_pow,←mul_sum];ring

theorem second_scale (A : ℝ) (T : Duet.Kernel L) :
    Duet.second (A • T) = A^2 * Duet.second T := by
  simp only [Duet.second,Pi.smul_apply,smul_eq_mul,mul_pow,←mul_sum];ring

omit [NeZero L] in
theorem force_scale (d : Momentum → ℝ) (A t : ℝ) :
    TripleSquare.dual 𝑺 𝑫 (Plume.force (2*a) (1/a) w A t d) =
      (A*t) • Barb.reference (2*a) (1/a) w d := by
  funext p q
  simp only [Barb.reference,Pi.smul_apply,smul_eq_mul,TripleSquare.dual,
    TripleSquare.legs,Plume.force];ring

theorem result (T : Duet.Kernel L) :
    Duet.residual t 𝕗 ((A*t) • T) + b • 𝕪 =
      (A*t) • defect a w t b d T := by
  funext p
  simp only [Duet.residual,Duet.marginal,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    ←mul_sum,defect,Plume.force,Plume.pair];ring

end Larch
end Moat
