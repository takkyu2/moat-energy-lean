module

public import Moat.PineBalance
public import Moat.Willow

/-! # A quantitative witness for the remote test used by the transverse lower bound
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
local notation "𝑴" => Linden.rate ψ N j₀ δ₁ d A u r t

theorem transfer {a t x y z c b : ℝ} (h₁ : c/2 ≤ a+b) (h₂ : |a+t| ≤ x+y+z) :
    c/2 ≤ |t|+b+x+y+z := by
  linarith only [h₁,(abs_le.mp h₂).2,neg_le_abs t]

theorem witness (hz : Plateau.Window r s ξ 𝒵)
    (hW : ((𝒲).card:ℝ) ≤ B*(𝒵).card) (hB : 0 ≤ B) (hρ : 1 < ρ) (ha : 0 < a) (hb : 0 < b)
    (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N) (hj : 3 ≤ 4^j*h)
    (p : Thicket.Grid d α n) (hp : 𝑷)
    (hi : ∀ c y, idle ρ (T₀ c y)) (hT : ∀ c y φ, ‖T₀ c y φ‖ ≤ 2*‖φ‖)
    (eq : ∀ f, Sill.target 𝜎 ρ f (T₁+T₂) ψ =
      Sill.target 𝜎 ρ f (applied ρ β b i₁ i₂ i₃ W₀ 𝒇 𝒈 𝑼 ha T₀) ψ)
    (hgap : 100*(s+16*r) ≤ 8*d)
    (sc : 𝔖) (hn : (N:ℝ) ≤ ν^2*𝑉)
    (hx : (102*δ*L)^2*occ ψ (univ \ 𝒮) ≤ 𝑉)
    (p₀ : 𝑹) (hA : 64*A ≤ 1/1000) (ht : 0 < t) (ht' : 𝚫 ≤ t) (hL : 1 ≤ t*L) (htN : (N:ℝ) ≤ t*𝑉)
    (hr : t ≤ r) (hv : ν ≤ 1)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hm : 0 ≤ C) (hn₁ : (1-ε)*C ≤ N) (hn₂ : (N:ℝ) ≤ 2*C)
    (harea : area 𝒇 ≤ C)
    (hi₁ : ∀ o x, idle ρ (T₁ o x)) (ht₁ : ∀ o x φ, ‖T₁ o x φ‖ ≤ 1*‖φ‖)
    (hi₂ : ∀ o x, idle ρ (T₂ o x)) (ht₂ : ∀ o x φ, ‖T₂ o x φ‖ ≤ 3*ε*‖φ‖)
    (hs : 3*N ≤ 4*Axial.readout ρ T₁ 𝒇 𝒇 ψ + (1+27*ε)*C) :
    C/2 ≤ |Sill.target 𝜎 ρ 𝑭 (T₁+T₂) ψ| +
      30*ε*C + 𝑴 + 4*n*𝔈*𝑉 + shift ψ α t ν 𝚫 := by
  have hl := Willow.bounded hρ hε' hi₁ ht₁ hi₂ ht₂
  have hcore := Axial.core_unit (L:=L) (t:=u) p.pos (by linarith only [p₀.small])
    (by linarith only [p₀.depth,p₀.small])
  have h₁ := Willow.signal hψ hρ hε hm hn₁ hn₂ hcore harea hi₂ ht₂ hs
  have h₂ := balance hz hW hB hρ ha hb hψ he hj p hp hi hT eq hl hgap sc hn hx p₀ hA ht ht' hL htN hr hv
  exact transfer h₁ h₂

end Pine
end Moat
