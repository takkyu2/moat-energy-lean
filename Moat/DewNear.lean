module

public import Moat.DewTotal

/-! # Near arcs for the witness of the sharp remote bound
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
variable {o e : Bool} {W : Finset (Site L)}
open Moat.Mirror
variable {T₀ T₁ T₂ : Bool → Mirror.Test I L} {σ : Site L → ℝ}

variable {W₀ : Finset (Site L)} {i₁ i₂ i₃ : I}
local notation "𝒵" => pieces L r
local notation "𝒴" => disk L s
local notation "𝒲" => disk L (s+16*r)
local notation "𝜎" => Plateau.gate 𝒵 𝒴 𝒲
local notation "𝒇" => Axial.core (L:=L) d u
local notation "𝒈" => Twin.outer (L:=L) d u v
local notation "𝑼" => Thicket.list 𝒵 𝒴 𝒲 d α r w n

theorem annuli (hz : Plateau.Window r s ξ 𝒵)
    (hW : ((𝒲).card:ℝ) ≤ B*(𝒵).card) (hB : 0 ≤ B) (hρ : 1 < ρ) (ha : 0 < a) (hb : 0 < b)
    (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N) (sc : Range L N j h r d w v α μ)
    (hn : n ≤ j) (hk : (N:ℝ) ≤ K*a*𝑉)
    (p : Thicket.Grid d α n) (hl : Screen.Limited (joint ρ T₁) 8)
    (hi : ∀ c y, idle ρ (T₀ c y)) (hT : ∀ c y φ, ‖T₀ c y φ‖ ≤ 2*‖φ‖)
    (eq : ∀ f, Sill.target 𝜎 ρ f T₁ ψ =
      Sill.target 𝜎 ρ f (applied ρ β b i₁ i₂ i₃ W₀ 𝒇 𝒈 𝑼 ha T₀) ψ)
    (hgap : 100*(s+16*r) ≤ 8*d) (o : Bool) :
    |diagonal ψ (Sieve.mask 𝜎 (joint ρ T₁)) o d r -
      diagonal ψ (Sieve.mask 𝜎 (joint ρ T₁)) o (α/8) r| ≤
      2*10^165*factor I ρ b B K*(h*μ*𝑉) := by
  refine (Thicket.sum_bound hz hW hB hρ ha hb hψ he sc.toScale p hl hi hT eq hgap o).trans ?_
  rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (total sc p hn (Canopy.state hψ o) (by rwa [Canopy.energy])
    hρ ha hb hB hk) (by norm_num)

end Dew
end Moat
