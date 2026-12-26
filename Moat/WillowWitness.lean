module

public import Moat.Willow

/-! # The lower signal for exactly the remote witness
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Willow
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral
open Moat.Dual Moat.Aperture Moat.Record Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q i l : Site L}
    {Z Y W : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s ξ : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {T U : Tag L} {o : Bool}
local notation "𝑉" => volume L
local notation "𝑋" => innerCut L d h
local notation "𝑌" => Axial.cap (L:=L) d h true
local notation "𝑬" => edges L (16*δ^2) h


open Moat.Mirror Moat.Thicket
variable {I : Type} [Fintype I] [Nonempty I]
    {T₀ T₁ T₂ : Bool → Mirror.Test I L} {σ : Site L → ℝ}
    {K ρ β μ ε ξ₀ B₀ x z H : ℝ}

variable {W₀ : Finset (Site L)} {i₁ i₂ i₃ : I}
local notation "𝒵" => pieces L r
local notation "𝒴" => disk L s
local notation "𝒲" => disk L (s+16*r)
local notation "𝜎" => Plateau.gate 𝒵 𝒴 𝒲
local notation "𝒇" => Axial.core (L:=L) d u
local notation "𝒈" => Twin.outer (L:=L) d u v
local notation "𝑼" => Thicket.list 𝒵 𝒴 𝒲 d α r w n

theorem transfer {c m p t e a : ℝ} (hp : c/2 ≤ p+m)
    (he : |p+t| ≤ e+2*(2*10^165*a)) :
    c/2 ≤ |t|+m+e+4*10^165*a := by
  linarith only [hp,(abs_le.mp he).2,neg_le_abs t]

set_option maxHeartbeats 600000 in
theorem witness (hz : Plateau.Window r s ξ 𝒵)
    (hW : ((𝒲).card:ℝ) ≤ B*(𝒵).card) (hB : 0 ≤ B) (hρ : 1 < ρ) (ha : 0 < a) (hb : 0 < b)
    (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N) (sc : Dew.Range L N j h r d w v α μ)
    (hn : n ≤ j) (hk : (N:ℝ) ≤ K*a*𝑉)
    (p : Thicket.Grid d α n)
    (hi : ∀ c y, idle ρ (T₀ c y)) (hT : ∀ c y φ, ‖T₀ c y φ‖ ≤ 2*‖φ‖)
    (eq : ∀ f, Sill.target 𝜎 ρ f (T₁+T₂) ψ =
      Sill.target 𝜎 ρ f (applied ρ β b i₁ i₂ i₃ W₀ 𝒇 𝒈 𝑼 ha T₀) ψ)
    (hgap : 100*(s+16*r) ≤ 8*d)
    {j₀ : ℕ} (p₀ : Meadow.Region L N j₀ δ d A u r (s+16*r))
    (ht : 0 < B₀*w) (hl : 1 ≤ B₀*w*L) (hn₀ : (N:ℝ) ≤ B₀*w*𝑉) (hr : B₀*w ≤ r)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hm : 0 ≤ C) (hn₁ : (1-ε)*C ≤ N) (hn₂ : (N:ℝ) ≤ 2*C)
    (harea : area 𝒇 ≤ C)
    (hi₁ : ∀ o x, idle ρ (T₁ o x)) (ht₁ : ∀ o x φ, ‖T₁ o x φ‖ ≤ 1*‖φ‖)
    (hi₂ : ∀ o x, idle ρ (T₂ o x)) (ht₂ : ∀ o x φ, ‖T₂ o x φ‖ ≤ 3*ε*‖φ‖)
    (hs : 3*N ≤ 4*Axial.readout ρ T₁ 𝒇 𝒇 ψ + (1+27*ε)*C) :
    C/2 ≤ |Sill.target 𝜎 ρ (EdgeMask.arcPart L α B₀ w) (T₁+T₂) ψ| +
      30*ε*C + Meadow.rate ψ N j₀ δ d A u r (B₀*w) + 4*10^165*Dew.factor I ρ b B K*(h*μ*𝑉) := by
  have hJ := bounded hρ hε' hi₁ ht₁ hi₂ ht₂
  have hU : Screen.Limited (Sieve.mask 𝜎 (joint ρ (T₁+T₂))) 16 := by
    convert Thicket.gate hJ hz using 1
    norm_num
  have hcore := Axial.core_unit (L:=L) (t:=u) p.pos (by linarith only [p₀.small])
    (by linarith only [p₀.depth,p₀.small])
  have h₁ := signal hψ hρ hε hm hn₁ hn₂ hcore harea hi₂ ht₂ hs
  have h₂ := Meadow.balance p₀ hψ hJ hU (Meadow.flat hz _ _) (Thicket.centered hz _ _)
    (by linarith only [p.pos,p.first] : 0 < α) (by linarith only [p.small]) ht hl hn₀ hr
    (Dew.annuli hz hW hB hρ ha hb hψ he sc hn hk p hJ hi hT eq hgap)
  rw [Meadow.square,Thicket.masked] at h₂
  unfold Sill.target EdgeMask.arcPart
  rw [mul_assoc (4*10^165:ℝ)]
  apply transfer h₁
  simpa only [mul_assoc] using h₂

end Willow
end Moat
