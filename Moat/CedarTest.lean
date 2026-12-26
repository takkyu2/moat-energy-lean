module

public import Moat.CedarSlice

/-! # The normalized exchanged witness obeys the kinetic pair estimate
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

theorem response (hc : 0 < c) (ω : ℝ) (l : I) (Q : Site L → Site L → ℝ)
    (T : Mirror.Test I L) (ψ : Wave (Site L)) (f : Site L → ℝ) (H : Site L → Site L → ℝ) :
    Grove.response ω (fun k => Reed.put ω l (Q k) T) ψ f H =
      c*line (Reed.family ω l c Q T) ψ f H := by
  rw [Localized.line,mul_sum,Grove.response]
  exact sum_congr rfl fun i _ => Screen.P_divided hc ..

def logarithmic (ω τ σ d : ℝ) (S : Finset (Site L)) (ψ : Wave (Site L)) :=
  2*(√(Grove.normCost ω (Grove.cost (τ/4) σ) 1 d S ψ)*√(kinetic ψ))

theorem rescale (hc : 0 < c) (ω τ σ d : ℝ) (S : Finset (Site L)) (ψ : Wave (Site L)) :
    2*(√(Grove.normCost ω (Grove.cost (τ/4) σ) (c^2) d S ψ)*√(kinetic ψ)) =
      c*logarithmic ω τ σ d S ψ := by
  have hx : Grove.normCost ω (Grove.cost (τ/4) σ) (c^2) d S ψ =
      c^2*Grove.normCost ω (Grove.cost (τ/4) σ) 1 d S ψ := by unfold Grove.normCost;ring
  rw [hx,sqrt_mul (sq_nonneg _),sqrt_sq hc.le,logarithmic]
  ring

include s

theorem normalized (hτ : τ ≤ 1/64) (hd : 0 < δ) (hr : h₀ ≤ δ^2) (ht : h₀ ≤ σ)
    (ha : 40*δ < τ) (hη : 24*θ ≤ 𝜂) (hg : 𝓜)
    (hl : 64 ≤ d*(u*L)) (hw : 1 < ω) (hψ : ‖ψ‖ = 1) (hc : 0 < c)
    (hi : ∀ y, Mirror.idle ω (T y)) (hV : ∀ y v, ∑ j, ‖𝓥 j y v‖^2 ≤ c^2*‖v‖^2) :
    |line 𝕄 ψ 𝒜 𝓗| ≤ logarithmic ω τ σ d 𝒮 ψ := by
  have he : ∀ i y, Mirror.idle ω (𝓥 i y) :=
    fun i y => (Receiver.port_hidden ω l (Q) y i).raise.comp (hi y)
  have hx := signal (o:=o) s hτ hd hr ht ha hη hg hl hw hψ (sq_nonneg c) he hV
  rw [response hc,abs_mul,abs_of_pos hc,rescale hc] at hx
  exact le_of_mul_le_mul_left hx hc

end Cedar
end Moat
