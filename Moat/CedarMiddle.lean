module

public import Moat.CedarTest
public import Moat.CedarMove
public import Moat.CedarSecond

/-! # The complete unequal-width estimate for an intermediate transverse band
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cedar

open Moat.Chords Moat.Pane Moat.Spectral Moat.Across Moat.Shear Moat.EdgeMask
open Moat.Tray Moat.Cloud
variable {L N j : ℕ} [NeZero L] {Z X S : Finset (Site L)} {k p q i : Site L}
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

def price (ψ : Wave (Site L)) (o : Bool) (N j : ℕ) (θ τ r b σ h t ω d : ℝ)
    (S : Finset (Site L)) :=
  Canopy.price (Canopy.look o ψ) N j h r θ τ b +
    8*(10^8*Relay.rankFee L r (3*b) N*((h*√N)/b)) +
    10^8*Relay.rankFee L r (3*σ) N*((h*√N)/t) +
    logarithmic ω τ σ d S ψ

theorem collect {x y z v w A B C D : ℝ} (hx : |x-y| ≤ C) (hz : |z| ≤ A)
    (hv : |z-x-v| ≤ 3*B) (hw : |v-w| ≤ 5*B) (he : |w| ≤ D) :
    |y| ≤ A+8*B+C+D := by
  simp only [abs_le] at *
  constructor <;> linarith

include s

theorem middle (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N)
    (hs : Spoke.Slice L h (r*τ) r θ τ) (hb : b = r*τ)
    (hj : 3 ≤ 4^j*h) (hθ : 8*θ ≤ τ) (hr' : r^2 ≤ θ^3) (hτ : τ ≤ 1/64)
    (ht₀ : 0 < t) (ht₁ : t ≤ b)
    (hd : 0 < δ) (hr : h₀ ≤ δ^2) (ht : h₀ ≤ σ) (ha : 40*δ < τ)
    (hη : 24*θ ≤ 𝜂) (hg : 𝓜) (hl : 64 ≤ d*(u*L)) (hu : 1100*𝚫 ≤ σ)
    (hw : 1 < ω) (hc : 0 < c)
    (hi : ∀ y, Mirror.idle ω (T y)) (hV : ∀ y v, ∑ j, ‖𝓥 j y v‖^2 ≤ c^2*‖v‖^2) :
    |line 𝕄 ψ 𝜈 𝓣| ≤ price ψ o N j θ τ r b σ h t ω d 𝒮 := by
  have hM : Free 𝕄 := Reed.free hw hc l hi hV
  have hh := hs.pos
  have hm := move (o:=o) s hψ he hh hM ht₀ ht₁
  have ha₀ := axial_error (o:=o) s hψ he hh hM hu
  rw [mismatch,Relay.line_diff,Relay.line_diff] at ha₀
  have h₁ := vector_error (o:=o) s hψ he hh hM hu
  have hx : line 𝕄 ψ 𝒜 𝓓 = line 𝕄 ψ 𝒜 𝓕 - line 𝕄 ψ 𝒜 𝓗 := Canopy.line_sub ..
  rw [hx] at h₁
  have h₂ := normalized (o:=o) s hτ hd hr ht ha hη hg hl hw hψ.unit hc hi hV
  have h₃ := Canopy.axis hψ hM s.frame hs he hj hθ hr' (by linarith only [hτ])
    (hs.inner.trans_eq hb.symm) hb.le (show b ≤ 2*b by linarith only [ht₀,ht₁]) o
  exact collect hm h₃ ha₀ h₁ h₂

end Cedar
end Moat
