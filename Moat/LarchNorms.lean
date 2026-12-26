module

public import Moat.BristleExterior
public import Moat.BristleAbsolute

/-! # Subadditivity estimates for the three error norms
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
local notation "𝑾" => star x a w 𝓠 𝓗
local notation "𝑨" => Loom.repair w β Z (𝒆 + 𝒔)
local notation "𝒉" => |(t/w)^2/2-log (1/w)| ≤ 1

theorem sum_weight (g : Site L → ℝ) (hg : ∀ p, 0 ≤ g p) (T U : Duet.Kernel L) :
    TripleSquare.weight 𝑺 g (T+U) ≤
      2*(TripleSquare.weight 𝑺 g T + TripleSquare.weight 𝑺 g U) := by
  simpa only [sub_neg_eq_add,TripleSquare.weight,Pi.neg_apply,neg_sq] using
    Barb.join 𝑺 g hg T (-U)

theorem sum_absolute (T U : Duet.Kernel L) :
    Duet.first (Moss.absolute (T+U)) ≤
      2*(Duet.first (Moss.absolute T) + Duet.first (Moss.absolute U)) := by
  refine le_trans ?_ (Loom.first_pair _ _)
  apply mul_le_mul_of_nonneg_left _ (volume_pos L).le
  refine sum_le_sum fun p _ => pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) ?_ _
  simp only [Moss.absolute,Pi.add_apply,←sum_add_distrib]
  exact sum_le_sum fun k _ => abs_add_le ..

theorem abs_sub (T U : Duet.Kernel L) :
    Duet.first (Moss.absolute (T-U)) ≤
      2*(Duet.first (Moss.absolute T) + Duet.first (Moss.absolute U)) := by
  have he : Moss.absolute (-U) = Moss.absolute U := by
    funext p
    simp only [Moss.absolute,Pi.neg_apply,abs_neg]
  simpa only [←sub_eq_add_neg,he] using sum_absolute T (-U)

theorem sum_norm (hw : 0 < w) (f g : Site L → ℝ) :
    Loom.norm w (f+g) ≤ 2*(Loom.norm w f + Loom.norm w g) := by
  rw [Loom.norm,Loom.norm,Loom.norm,←add_div,←mul_div_assoc,←sum_add_distrib,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) (volume_pos L).le
  rw [Pi.add_apply,←add_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (f j-g j)])
    (Loom.radius_pos hw j).le

end Larch
end Moat
