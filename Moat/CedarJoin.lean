module

public import Moat.CedarBands

/-! # A common price at width rτ for the entire angular grid
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cedar


open Moat.Chords Moat.Pane Moat.Spectral Moat.Across Moat.Shear Moat.EdgeMask
open Moat.Tray Moat.Cloud
variable {L N j : ℕ} [NeZero L] {Z X S : Finset (Site L)} {k q i : Site L}
    {θ τ r b d u σ h t e R α η a c ε : ℝ} {o : Bool}
    {f g₀ : Site L → ℝ} {H F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)}
local notation "𝑉" => volume L
local notation "𝒳" => Cloud.part L u
local notation "𝒵" => pieces L r
local notation "𝚫" => (2*((6:ℕ):ℝ)*u)

variable {n : ℕ} (s : Layout L θ τ r b u σ)
local notation "𝒟" => strip L θ σ b
local notation "𝒜" => high L θ u σ b
local notation "𝓕" => front L r τ b o
local notation "𝓗" => smooth L r τ b u o
local notation "𝜈" => sleeve L θ u σ

local notation "𝓔" => mismatch L θ u σ b
local notation "𝓓" => (front L r τ b o - smooth L r τ b u o)
local notation "𝓑" => shell L (3*b)

open Moat.Dual Moat.Localized Moat.Record
variable {A B w : ℝ} {M : Family L Unit (Site L)}
local notation "𝚵" => Relay.rankFee L r (3*b) N
local notation "𝑬" => (h*√N)
local notation "𝚪" => (10^8*𝚵*(𝑬/b))

local notation "𝓣" => front L r τ t o
local notation "𝓝" => Relay.rankFee L r (3*σ) N

open Moat.Mirror
variable {δ h₀ ω G : ℝ} {I : Type} [Fintype I] [Nonempty I]
    {T : Mirror.Test I L} {Q : Site L → Site L → ℝ} {l : I}
local notation "𝒮" => edges L (16*δ^2) h₀
local notation "𝜂" => (e*(τ/4)/10^9)
local notation "𝓜" => Grove.Mesh L 6 d e (τ/4) (3*b) R σ
local notation "𝓥" => (fun k => Reed.put ω l (Q k) T)
local notation "𝕄" => Reed.family ω l c Q T

variable {y : ℝ}
open Moat.Ladder
local notation "𝕥" => selected r w τ

variable (p : Bands L θ r u σ w d e R δ h₀ y h α)
include p

theorem join (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N)
    (hj : 3 ≤ 4^j*h) (hθ : 8*θ ≤ τ) (ht : τ ≤ α) (hw : 1 < ω) (hc : 0 < c)
    (hi : ∀ y, Mirror.idle ω (T y)) (hV : ∀ y v, ∑ j, ‖𝓥 j y v‖^2 ≤ c^2*‖v‖^2) :
    |line 𝕄 ψ 𝜈 (front L r τ 𝕥 o)| ≤
      price ψ o N j θ τ r (r*τ) σ h 𝕥 ω d 𝒮 := by
  have hs := p.slice hθ ht
  have hr := hs.rpos
  have hτ := ht.trans p.last
  have h₁ := p.lower hθ
  rcases le_total (r*τ) σ with h|h
  · have hx := p.angle
    have hh := same hr (lt_of_lt_of_le (by positivity) p.cut) p.low hs.tau h
    rw [hh]
    have h₀ : Layout L θ τ r σ u σ :=
      { p.base with side := p.base.scale.trans hs.ratio }
    exact small h₀ hψ he (Reed.free hw hc l hi hV) hs hj hθ p.curved
      (by linarith only [hτ]) hs.inner h le_rfl ω d _
  have hy := le_of_mul_le_mul_left (p.range.trans h) hr
  have hg := grow p.threshold hy hs.top p.radius p.wide
  have h₂ : e*(y/4)/10^9 ≤ 𝜂 := by have := p.wide.cost;gcongr
  exact middle (p.wide_base hθ ht h) hψ he hs rfl hj hθ p.curved hτ
    (p.step.trans_le h₁) (min_le_left ..) p.edges p.scale p.depth
    (p.far.trans_le hy) (p.width.trans h₂) hg p.regular p.tiny hw hc hi hV

end Cedar
end Moat
