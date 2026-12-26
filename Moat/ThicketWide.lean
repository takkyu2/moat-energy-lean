module

public import Moat.ThicketSmall

/-! # Changing the two annular radii together for a bounded witness
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Thicket
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan
open Moat.Ladder Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}


variable {o e : Bool} {α₀ β ρ ξ Λ₀ : ℝ} {W : Finset (Site L)}

open Moat.Mirror
variable {I : Type} [Fintype I] [Nonempty I]
    {T₀ T₁ T₂ : Bool → Mirror.Test I L} {σ : Site L → ℝ}
    {U : Tag L}

variable {W₀ : Finset (Site L)} {i₁ i₂ i₃ : I}
local notation "𝒵" => pieces L r
local notation "𝒴" => disk L s
local notation "𝒲" => disk L (s+16*r)
local notation "𝜎" => Plateau.gate 𝒵 𝒴 𝒲
local notation "𝒇" => Axial.core (L:=L) d u
local notation "𝒈" => Twin.outer (L:=L) d u v
local notation "𝑼" => list 𝒵 𝒴 𝒲 d α r w n

def radial (ψ : Wave (Site L)) (h τ t : ℝ) :=
  128000*Ladder.fee L τ (h*count ψ h τ) (count ψ h τ) t

theorem change (hψ : State .hard N ψ) (hT : Screen.Limited T 16)
    (o : Bool) (θ : ℝ) (hh : 0 < h) (ht : 0 < t) (htr : t ≤ r) (hr : r ≤ τ)
    (hl : 1 ≤ t*L) : |bandPair ψ T o θ τ r - bandPair ψ T o θ τ t| ≤ radial (Canopy.look o ψ) h τ t := by
  have he (u : ℝ) : bandPair ψ T o θ τ u =
      16*Fan.pair (Canopy.look o ψ) (Canopy.read o (Screen.divided 16 T)) θ τ u := by
    rw [Fan.pair,Canopy.pair,bandPair]
    exact Screen.P_divided (by norm_num) ..
  rw [he,he,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 16)]
  exact (mul_le_mul_of_nonneg_left (Ladder.variation (Canopy.state hψ o).unit
    (Canopy.solo (hT.solo (by norm_num)) o) θ hh ht htr hr hl)
    (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by rw [radial];ring)

end Thicket
end Moat
