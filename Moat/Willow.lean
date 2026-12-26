module

public import Moat.MeadowBalance

/-! # Size and clean bound of the joint witness at the center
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

theorem bounded (hρ : 1 < ρ) (hε : ε ≤ 1)
    (hi : ∀ o x, idle ρ (T₁ o x)) (ht : ∀ o x φ, ‖T₁ o x φ‖ ≤ 1*‖φ‖)
    (hi' : ∀ o x, idle ρ (T₂ o x)) (ht' : ∀ o x φ, ‖T₂ o x φ‖ ≤ 3*ε*‖φ‖) :
    Screen.Limited (joint ρ (T₁+T₂)) 8 := by
  rw [show (8:ℝ) = 4+4 by norm_num]
  refine Thicket.limited hρ (fun o x => (hi o x).plus (hi' o x)) ?_
  intro o x φ
  rw [Pi.add_apply,Pi.add_apply,LinearMap.add_apply]
  refine (norm_add_le ..).trans ?_
  linarith only [ht o x φ,ht' o x φ,mul_le_mul_of_nonneg_right hε (norm_nonneg φ)]

theorem signal (hψ : State .hard N ψ) (hρ : 1 < ρ) (hε : 0 < ε)
    (hm : 0 ≤ C) (hn : (1-ε)*C ≤ N) (hn' : (N:ℝ) ≤ 2*C)
    (hu : UnitMask f) (ha : area f ≤ C)
    (hi : ∀ o x, idle ρ (T₂ o x)) (ht : ∀ o x φ, ‖T₂ o x φ‖ ≤ 3*ε*‖φ‖)
    (hs : 3*N ≤ 4*Axial.readout ρ T₁ f f ψ + (1+27*ε)*C) :
    C/2 ≤ P ψ (joint ρ (T₁+T₂)) f f + 30*ε*C := by
  have hh := (hu.mass_le hψ).trans hn'
  have hx := Beacon.read_le hρ (by positivity) hm hi ht hψ.unit hh hh ha
  rw [←Thicket.readout,Beacon.read_add]
  linarith only [hs,hn,abs_le.mp hx,mul_nonneg hε.le hm]

end Willow
end Moat
