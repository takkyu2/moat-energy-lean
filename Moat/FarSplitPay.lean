module

public import Moat.FarSplitSupport
public import Moat.FarSplitPrice

/-! # All repair charges in units of a single incident energy
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace FarSplit
open FourLeg Chords SplitLeg
variable {L : ℕ} [NeZero L] {Q P k l p q u v : Site L} {e : Bool}
    {t a b Y w h H D K C ε r ρ β Z : ℝ} {T U : Duet.Kernel L} {A B : Array4 L ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
local notation "𝑸" => pole L e
local notation "𝑷" => prob e C H h D
local notation "𝒓" => 𝑺+pole L e
local notation "𝑨" => main e C H h D U
local notation "𝑫" => Scatter.prob C H h D
variable (m : Scatter.Range L r K (a/2) C ε H h D)
def repair (e : Bool) (C H h D β Z : ℝ) (U : Duet.Kernel L) :=
  ArcFill.repair (𝑺+pole L e) β Z (step e) (main e C H h D U)
def fee (Z C H h : ℝ) := 4*(Z+2+2*(8*C))^2 * (ArcFill.fraction Z H h * 4)

local notation "𝑹" => repair e C H h D β Z U
variable (j : ArcFill.Grid L β Z h D H (8*C) ρ)
include j
theorem fraction_pos : 0 ≤ ArcFill.fraction Z H h := by
  have ht := j.thick
  have hh := j.low
  unfold ArcFill.fraction;positivity

theorem loss_pos : 0 ≤ ArcFill.loss Z (8*C) H ρ h := by
  apply mul_nonneg (by norm_num : (0:ℝ) ≤ 8)
  refine add_nonneg ?_ (mul_nonneg j.side_nonneg (fraction_pos j))
  have ht := j.thick
  have hh := j.low
  have hc : 0 < 8*C := zero_lt_one.trans_le j.wide
  unfold ArcFill.headLoss
  positivity

include m
theorem pay (ht : placed 𝑺 a H ρ U) (hb : debt 𝒓 kin 𝑨 ≤ b) :
    Slice.total 𝒓 𝑨 ≤ 4*b/h^2 ∧
    Slice.total 𝒓 𝑹 ≤ ArcFill.fraction Z H h * (4*b)/h^2 ∧
    debt 𝒓 kin 𝑹 ≤ fee Z C H h*b ∧ debt 𝒓 bend 𝑹 ≤ 9*(fee Z C H h*b) ∧
    Duet.second (row 𝒓 (𝑨-𝑹) - (face 𝒓 𝑨 + Slice.swap (face 𝒓 𝑨))) ≤
      ArcFill.loss Z (8*C) H ρ h * (4*b) := by
  have hh := (radial m (e:=e) (U:=U)).trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  have hu := mul_le_mul_of_nonneg_left hh (fraction_pos j)
  have hs := shape m (e:=e) ht
  have hq := strip (e:=e) (C:=C) (h:=h) (D:=D) ht
  obtain ⟨hu₁,hu₂,hu₃⟩ := j.pay (height_pole m.box e) hs hq
  have hx := (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ 4*(Z+2+2*(8*C))^2)).trans_eq
      (show _ = fee Z C H h*b by unfold fee;ring)
  exact ⟨(j.size hs).trans (div_le_div_of_nonneg_right hh (sq_nonneg _)),
    hu₁.trans (div_le_div_of_nonneg_right hu (sq_nonneg _)),hu₂.trans hx,
    hu₃.trans (mul_le_mul_of_nonneg_left hx (by norm_num)),
    (j.contact hs hq).trans (mul_le_mul_of_nonneg_left hh (loss_pos j))⟩

end FarSplit
end Moat
