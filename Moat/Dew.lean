module

public import Moat.ThicketSum
public import Moat.WheelSum

/-! # Elementary scale inequalities for summing the small arcs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dew
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan
open Moat.Ladder Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}


open Moat.Thicket
variable {μ G ρ K H x y z₀ ξ β ε : ℝ}
    {I : Type} [Fintype I] [Nonempty I]
local notation "𝑉" => volume L
local notation "𝒕" => selected r w τ
local notation "𝒄" => Ladder.count ψ h τ

structure Range (L N j : ℕ) (h r d w v α μ : ℝ) : Prop
    extends Thicket.Scale L j h r d w v α where
  mu : 0 < μ
  density : (N:ℝ) ≤ r*w*volume L
  front : (√j+1)*√w*√(√α) ≤ μ
  area : √r*√α ≤ μ
  step : (√j+1)*√N ≤ μ*√r*√(volume L)
  tail : √(√α)*√N ≤ μ*√w*√(volume L)
  last : (N:ℝ) ≤ μ*volume L*(r*d)
  shift : (j:ℝ)*(r^2*√r) ≤ h*μ

def amount (ψ : Wave (Site L)) (j : ℕ) (h r d w μ τ : ℝ) :=
  ((√j+1)*√w*√(√τ)+μ*Spoke.angular d τ+√r*√τ)*volume L +
    √(volume L)*Wheel.load ψ h r w τ + (Ladder.count ψ h τ)^2/(r*d)

theorem amount_pos (ψ : Wave (Site L)) (j : ℕ) (h w τ : ℝ) (hr : 0 < r) (hd : 0 < d)
    (hμ : 0 < μ) : 0 ≤ amount ψ j h r d w μ τ := by
  have := volume_pos L
  have := Ladder.count_pos ψ h τ
  unfold amount Spoke.angular Wheel.load
  positivity

def weight (I : Type) [Fintype I] (ρ b B K : ℝ) :=
  2*√(1/b^2+Mirror.fee I ρ*B*128000*K)

theorem gain_le (sc : Range L N j h r d w v α μ) (hd : d ≤ τ)
    (hρ : 1 < ρ) (ha : 0 < a) (hb : 0 < b) (hB : 0 ≤ B)
    (hk : (N:ℝ) ≤ K*a*𝑉) :
    Thicket.gain I ρ a b B r w τ * √N ≤ weight I ρ b B K * (√τ*√𝒕*√𝑉) := by
  have hp := sc.toScale.dpos.trans_le hd
  have ht := sc.pos.trans_le (sc.low.trans (sc.toScale.lowest hd))
  have hf := Mirror.fee_pos I hρ
  have hv := volume_pos L
  have hx := sc.density.trans (mul_le_mul_of_nonneg_right (sc.toScale.enough hd) hv.le)
  have hk₀ : 0 ≤ K := by
    by_contra! he
    exact (Nat.cast_nonneg (α:=ℝ) N).not_gt
      (hk.trans_lt (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos he ha) hv))
  rw [Thicket.gain,Reed.gain,weight,mul_assoc,mul_assoc (2:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [←sqrt_mul hp.le,←sqrt_mul (by positivity),←sqrt_mul (by positivity),
    ←sqrt_mul (by positivity)]
  apply sqrt_le_sqrt
  rw [add_mul,add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hx (by positivity)) ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ ha]
  linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ Mirror.fee I ρ*B*128000*τ*𝒕 by positivity)]

end Dew
end Moat
