module

public import Moat.FrostSum
public import Moat.MeadowBalance

/-! # Exact agreement of the new gate with the primary test near zero momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Pine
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
open Moat.Thicket Moat.Frost
variable {σ₀ μ E R₀ y δ₀ h₀ : ℝ}
local notation "𝒳" => Cloud.part L μ
local notation "𝜎" => Vane.window 𝒳 8 𝒵 𝒴 𝒲
local notation "𝒇" => Axial.core (L:=L) d u
local notation "𝜈" => Cedar.sleeve L d μ σ₀
local notation "𝒈" => (𝜈 - 𝒇)
local notation "𝑼" => Bower.list 𝒳 8 𝒵 𝒴 𝒲 d α r w n
local notation "𝑷" => Cedar.Bands L d r μ σ₀ w δ E R₀ δ₀ h₀ y h α
local notation "𝒮" => edges L (16*δ₀^2) h₀
local notation "𝓣" => Sieve.mask 𝜎 (joint ρ T₁)
variable {ν D₀ G K : ℝ}
local notation "𝑉" => volume L
local notation "𝔖" => Scales I j d r w σ₀ α ν D₀ ρ a b B G K
local notation "𝔈" => amount r w h ν D₀ G K

variable {j₀ : ℕ} {δ₁ ε : ℝ}
local notation "𝑹" => Meadow.Region L N j₀ δ₁ d A u r (s+16*r)
local notation "𝑭" => Vane.far 𝒳 8 α (2*t)
local notation "𝚫" => (2*((8:ℕ):ℝ)*μ)
local notation "𝑴" => Meadow.rate ψ N j₀ δ₁ d A u r t

theorem agree (hz : Plateau.Window r s ξ 𝒵) (hp : 𝑷)
    (ψ : Wave (Site L)) (T : Tag L) :
    Meadow.Agree ψ T (Sieve.mask 𝜎 T) (r/8) := by
  intro k q he
  have hh : gap (k+q) 0 + 𝚫 ≤ 4*r := by
    norm_num
    linarith only [he,hp.base.motion,hp.base.bound,hp.base.smooth,hz.frame.1]
  rw [Sieve.atom,(Vane.values hz hp.base.ready hp.base.near 8).2.1 _ hh,one_mul]

end Pine
end Moat
