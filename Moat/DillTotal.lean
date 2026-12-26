module

public import Moat.DillMatch
public import Moat.AxialMesh

/-! # The linear normalization of the narrow frame and its exact weighted mean
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dill
open Moat.Contour Moat.Transfer
open Moat.LZ hiding gap
variable {C H D x w a p r : ℝ} {β : Transfer.Point → ℝ}
    {v q : Momentum} {t : ℝ}
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

open Moat.Chords Moat.Shear Moat.Tiles Moat.Ribbon Moat.Balsa
variable {L : ℕ} [NeZero L] {i o : Bool} {k u l m j ζ v₀ : Site L}
    {e τ δ θ b h : ℝ} {A Z W : Finset (Site L)}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑺" => spin L o i

local notation "𝑫" => Offset.location
local notation "𝒄" => (C*w)

variable {α B R : ℝ}
local notation "𝒊" => Hyssop.sign o m
local notation "𝑹" => Balsa.spin L o (Hyssop.sign o m)

open Moat.Tray
variable {X : Finset (Site L)} {n : ℕ} {d : ℝ} {f : Site L → Site L → ℝ}
local notation "𝛥" => (2*(n:ℝ)*r)
local notation "𝑿" => (Cloud.part L r)

local notation "𝒟" => (blend X n (raw C w θ β o m))
local notation "𝒮" => (sample w β o (Hyssop.sign o ζ))

def total (W : Finset (𝑲)) := (√(Axial.normSq W))⁻¹ * W.card

theorem total_pos (h : Pane.Frame b W) : 0 < total W :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (Axial.pos h))) h.pos

theorem total_sum (h : Pane.Frame b W) (ζ : 𝑲) :
    ∑ m, Axial.entry W m ζ = total W := by
  simp only [Axial.entry,←mul_sum,total]
  exact congrArg _ (((Equiv.subLeft ζ).sum_comp (Pane.kernel W)).trans (Screen.soft_total h.pos 3))

theorem total_sq (h : Pane.Frame b (Cloud.pieces L b)) :
    b^2 * 𝑽 / 1024 ≤ total (Cloud.pieces L b)^2 := by
  refine ((Cloud.part_bound h.1 h.2.1).1.trans
    (Nat.cast_le.mpr (card_le_card (show Cloud.part L b ⊆ Cloud.pieces L b
      from subset_union_left)))).trans ?_
  have hp := Axial.pos h
  have hc := h.pos
  rw [total,mul_pow,inv_pow,sq_sqrt hp.le]
  field_simp
  exact Axial.upper h

def ratio (W : Finset (𝑲)) (ζ m : 𝑲) := Axial.entry W m ζ / total W

theorem positive_ratio (h : Pane.Frame b W) (ζ m : 𝑲) : 0 ≤ ratio W ζ m :=
  div_nonneg (Axial.entry_pos ..) (total_pos h).le

theorem unit (h : Pane.Frame b W) (ζ : 𝑲) : ∑ m, ratio W ζ m = 1 := by
  simp only [ratio,←sum_div,total_sum h,div_self (total_pos h).ne']

theorem average (hL : 4 ∣ L) (hs : Scale x L α B w) (h : Tame C β)
    (hx : 4*x^350 ≤ 1/8) (hw : C*w ≤ 1/16) (hθ : θ ≤ x^360)
    (hz : height ζ ≤ τ*w) (hj : jac o ζ ≤ θ/2)
    (hδ : 14*(δ*w) ≤ θ/2) (ht : τ*w+14*(δ*w) ≤ w/(16*C))
    (hW : Pane.Frame (δ*w) W)
    (hX : 0 < (X.card:ℝ)) (hr : ∀ i ∈ X, gap i 0 ≤ r)
    (he : 4*𝛥 + 28*(δ*w) ≤ 1/16) (k u : 𝑲) :
    |(∑ m, ratio W ζ m * blend X n (raw C w θ β o m) k u)-𝒮 (k-ζ) u|
      ≤ C*(12*(4*𝛥+28*(δ*w))/w) :=
  Wren.mean (positive_ratio hW ζ) (unit hW ζ) (fun _ hm =>
    estimate hL hs h hx hw hθ hz hj hδ ht hW (div_ne_zero_iff.mp hm).1 hX hr he k u)

end Dill
end Moat
