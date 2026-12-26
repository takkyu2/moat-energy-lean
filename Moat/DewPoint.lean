module

public import Moat.DewLoss

/-! # A summable pointwise cost independent of the occupied arc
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

def factor (I : Type) [Fintype I] (ρ b B K : ℝ) := 1+weight I ρ b B K

theorem one (I : Type) [Fintype I] (ρ b B K : ℝ) : 1 ≤ factor I ρ b B K :=
  le_add_of_nonneg_right (by unfold weight;positivity)

theorem point (sc : Range L N j h r d w v α μ) (hd : d ≤ τ)
    (hρ : 1 < ρ) (ha : 0 < a) (hb : 0 < b) (hB : 0 ≤ B)
    (hk : (N:ℝ) ≤ K*a*𝑉) (ψ : Wave (Site L)) :
    Thicket.cost I ρ a b B ψ N j h r d w τ ≤
      10^162*factor I ρ b B K*(h*amount ψ j h r d w μ τ+r^2*√r*𝑉) := by
  have hh := sc.pos
  have hf := one I ρ b B K
  have hf₀ := zero_le_one.trans hf
  have hu : Thicket.gain I ρ a b B r w τ * √N ≤ factor I ρ b B K*(√τ*√𝒕*√𝑉) :=
    (gain_le sc hd hρ ha hb hB hk).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (by positivity))
  have hm := amount_pos ψ j h w τ sc.toScale.rpos sc.toScale.dpos sc.mu
  have hv := volume_pos L
  have h₁ := le_mul_of_one_le_left (mul_nonneg hh.le hm) hf
  have h₂ : 0 ≤ factor I ρ b B K*(r^2*√r)*𝑉 := by positivity
  rw [Thicket.cost,Thicket.radial,Canopy.price]
  linarith only [global sc hd hf₀ hu ψ,vector sc hd hf₀ hu ψ,scalar sc hd ψ,
    shift sc hd hf₀ hu,h₁,h₂,mul_nonneg hh.le hm]

end Dew
end Moat
