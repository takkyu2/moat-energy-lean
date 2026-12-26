module

public import Moat.CedarMesh

/-! # Uniform hypotheses for both kinds of exchanged transverse bands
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

structure Bands (L : ℕ) [NeZero L] (θ r u σ w d e R δ h₀ y h α : ℝ) : Prop where
  base : Layout L θ θ r σ u σ
  step : 0 < h
  mesh : 1 ≤ h*L
  inner : h ≤ r*θ
  factor : 10^50*r ≤ θ
  curved : r^2 ≤ θ^3
  last : α ≤ 1/64
  cut : r*√θ ≤ w
  low : r*σ ≤ w^2
  threshold : 0 < y
  range : r*y ≤ σ
  radius : 96*r ≤ R
  far : 40*δ < y
  width : 24*θ ≤ e*(y/4)/10^9
  edges : 0 < δ
  scale : h₀ ≤ δ^2
  depth : h₀ ≤ σ
  wide : Grove.Mesh L 6 d e (y/4) (3*(r*y)) R σ
  regular : 64 ≤ d*(u*L)
  tiny : 1100*(2*((6:ℕ):ℝ)*u) ≤ σ

variable (p : Bands L θ r u σ w d e R δ h₀ y h α)
include p

theorem Bands.angle : 0 < θ := p.base.frame.1.trans_le p.base.scale

theorem Bands.slice (hθ : 8*θ ≤ τ) (ht : τ ≤ α) :
    Spoke.Slice L h (r*τ) r θ τ := by
  have hr := p.base.frame.1
  have hs : θ ≤ τ := by linarith only [hθ,p.angle]
  exact ⟨p.step,p.mesh,p.inner.trans (mul_le_mul_of_nonneg_left hs hr.le),le_rfl,
    p.factor,hs,by linarith only [ht,p.last],p.angle.trans_le hs⟩

theorem Bands.lower (hθ : 8*θ ≤ τ) : h ≤ 𝕥 := by
  have hr := p.base.frame.1
  have ht := p.angle
  have hs : θ ≤ τ := by linarith only [hθ,ht]
  have hw : 0 < w := lt_of_lt_of_le (by positivity) p.cut
  refine p.inner.trans (le_min (mul_le_mul_of_nonneg_left hs hr.le) ?_)
  rw [show r*θ = r*√θ*√θ by rw [mul_assoc,mul_self_sqrt ht.le]]
  exact mul_le_mul p.cut (sqrt_le_sqrt hs) (sqrt_nonneg _) hw.le

theorem Bands.wide_base (hθ : 8*θ ≤ τ) (ht : τ ≤ α) (hs : σ ≤ r*τ) :
    Layout L θ τ r (r*τ) u σ := by
  have hτ := ht.trans p.last
  have hr := p.base.frame.1
  exact { p.base with
    side := p.base.scale.trans (p.slice hθ ht).ratio
    bound := by linarith only [mul_le_mul_of_nonneg_left hτ hr.le,hr]
    depth := hs }

end Cedar
end Moat
