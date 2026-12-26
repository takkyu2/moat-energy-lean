module

public import Moat.ThicketAnnuli

/-! # Sum bound from the concrete small-arc list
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

theorem sum_bound (hz : Plateau.Window r s ξ 𝒵)
    (hW : ((𝒲).card:ℝ) ≤ B*(𝒵).card) (hB : 0 ≤ B) (hρ : 1 < ρ) (ha : 0 < a) (hb : 0 < b)
    (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N) (sc : Scale L j h r d w v α)
    (p : Grid d α n) (hl : Screen.Limited (joint ρ T₁) 8)
    (hi : ∀ c y, idle ρ (T₀ c y)) (hT : ∀ c y φ, ‖T₀ c y φ‖ ≤ 2*‖φ‖)
    (eq : ∀ f, Sill.target 𝜎 ρ f T₁ ψ =
      Sill.target 𝜎 ρ f (applied ρ β b i₁ i₂ i₃ W₀ 𝒇 𝒈 𝑼 ha T₀) ψ)
    (hgap : 100*(s+16*r) ≤ 8*d) (o : Bool) :
    |diagonal ψ (Sieve.mask 𝜎 (joint ρ T₁)) o d r -
      diagonal ψ (Sieve.mask 𝜎 (joint ρ T₁)) o (α/8) r| ≤
      2*∑ i : Fin n, cost I ρ a b B (Canopy.look o ψ) N j h r d w (Fan.width d i) := by
  rw [difference p (centered hz ψ (joint ρ T₁)) hgap]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [Fintype.sum_bool,two_mul]
  exact add_le_add ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun i _ => arc hz hW hB hρ ha hb hψ he sc p hl hi hT eq o true i))
    ((abs_sum_le_sum_abs ..).trans
      (sum_le_sum fun i _ => arc hz hW hB hρ ha hb hψ he sc p hl hi hT eq o false i))

end Thicket
end Moat
