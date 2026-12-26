module

public import Moat.LarchFactor

/-! # The exact normalized pair and trimer attain the soft energy up to a measured error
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
local notation "𝑻" => kernel (L:=L) x a w t b β Z d
local notation "𝑼" => repair (L:=L) x a w t b β Z d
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

def total (Q : Site L) (w v t : ℝ) (f : Site L → ℝ) (T : Duet.Kernel L) :=
  Duet.expense Q f T + TripleSquare.weight Q (Tiles.mass w) T +
    v/2*Duet.first (Duet.residual t f T)

def penalty (Q : Site L) (w : ℝ) (T : Duet.Kernel L) :=
  TripleSquare.weight Q (Loom.tariff w) T + w * Duet.first (Moss.absolute T)

theorem penalty_scale (s w : ℝ) (Q : Site L) (T : Duet.Kernel L) :
    penalty Q w (s • T) = s^2 * penalty Q w T := by
  have he : Moss.absolute (s • T) = |s| • Moss.absolute T := by
    funext p
    simp only [Moss.absolute,Pi.smul_apply,smul_eq_mul,abs_mul,mul_sum]
  rw [penalty,penalty,he,first_scale,sq_abs]
  have hw : TripleSquare.weight Q (Loom.tariff w) (s • T) =
      s^2 * TripleSquare.weight Q (Loom.tariff w) T := by
    simp only [TripleSquare.weight,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum]
    exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring
  rw [hw];ring

theorem exact_energy (h : Frame x L a w) (hd : Tame (1/x) d)
    (hv : 0 < v) (hb : b = v⁻¹) :
    total 𝑺 w v t 𝕗 𝕋 =
      Plume.base L (2*a) (1/a) w A t d b +
        (A*t)^2 * (𝑮 (𝑻 - 𝑹) + v/2 * Duet.first (defect a w t b d 𝑻)) := by
  subst b
  rw [total,Plume.finite h.box h.toScale hd (scalar _ (symmetric ..)) hv,
    force_scale,←smul_sub,weight_scale,result,first_scale]
  ring

theorem energy_bound (h : Frame x L a w) (hd : Tame (1/x) d)
    (hv : 0 < v) (hb : b = v⁻¹) :
    total 𝑺 w v t 𝕗 𝕋 + penalty 𝑺 w ((A*t) • 𝑼) ≤
      Plume.base L (2*a) (1/a) w A t d b +
      (A*t)^2*((1+v/2)*error L x a w t b β Z d) := by
  rw [exact_energy h hd hv hb,penalty_scale,add_assoc,←mul_add]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  unfold error penalty
  have h₁ := TripleSquare.positive 𝑺 (kinetic_pos w) (𝑻-𝑹)
  have h₂ := TripleSquare.first_ge (defect a w t b d (kernel (L:=L) x a w t b β Z d))
  have h₃ := TripleSquare.positive 𝑺 (Loom.tariff_nonneg w) 𝑼
  have h₄ := mul_nonneg h.width.le (TripleSquare.first_ge
    (Moss.absolute (repair (L:=L) x a w t b β Z d)))
  dsimp only
  linarith only [h₂,mul_nonneg hv.le (add_nonneg (add_nonneg h₁ h₃) h₄)]

end Larch
end Moat
