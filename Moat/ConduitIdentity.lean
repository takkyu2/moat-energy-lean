module

public import Moat.ConduitMatch

/-! # Matching the low and high coefficients in the presence of a second test
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Conduit
open Moat.Chords Moat.Patchwork
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Receiver Moat.Ascent Moat.Mirror Moat.Cloud Moat.Spectral
variable {α c b ε β δ R₁ R₂ D Λ B₀ : ℝ}

open Moat.Cutback

variable {x z a h E M P G : ℝ} {N : ℕ} {ψ : Wave (Site L)}
    {I K H : Type} [Fintype I] [Nonempty I] [Fintype K] [Fintype H]
    {T U : Bool → Mirror.Test I L} {V : Site L → Bool × K → Op I (Site L)}
    {σ f g : Site L → ℝ} {S : Bool → Site L → ℝ}
open Moat.Dual Moat.Axial Moat.Localized
variable {Z Y W : Finset (Site L)} {θ u w s a₀ : ℝ} {χ μ : Site L → ℝ}
    {P : Bool → K → Site L → ℝ} {V' : Site L → Bool × K → Op I (Site L)}
    {M M' : Site L → Bool × Label L → Op I (Site L)}
variable {R : ℝ} {Z₀ : Finset (Site L)}
local notation "𝒴" => Aperture.disk L R
local notation "𝒲" => Aperture.disk L (R+16*s)
local notation "𝚺" => Plateau.gate Z₀ 𝒴 𝒲
local notation "𝑓" => EdgeMask.arcPart L α B w


theorem identity (hr : 1 < r) (hα : 0 < α)
    (hy : Pane.Frame (d/16) Y) (hu : u ≤ d/4) (hB : B*w ≤ d/4)
    (hz : Pane.Frame a Z) (hw : (∀ k, gap k 0 ≤ 2*D → χ k = 1))
    (hs : Plateau.Window s R ε Z₀) (hh : 6*(R+16*s)+28*a ≤ D)
    (i j : I) (θ t : ℝ) (μ : Site L → ℝ)
    (M M' : Site L → Bool × Label L → Op I (Site L)) (ψ : Wave (Site L)) :
    let T := Beacon.mainTest r i Z θ t M
    let U := errorTest r i j Z θ t u χ M M'
    let V := M+modulate χ center M'
    let g := fun k => Tariff.band k*𝑓 k
    let H := Tariff.low (L:=L) α B w
    let F := Tariff.high α B w 𝒴 𝒲 μ 𝑓
    let P := 2*Receiver.line r F V (restrict u (Axial.mask Z Y θ d))
      (restrict (B*w) (EdgeMask.beam α d Y Z₀ 𝒴)) ψ
    Sieve.near 𝚺 r μ g 𝑓 H T ψ + P = Sill.target 𝚺 r 𝑓 (T+U) ψ - Sieve.near 𝚺 r μ g 𝑓 H U ψ := by
  let V := M+modulate χ center M'
  have hh' : 2*(3*(R+16*s))+28*a ≤ D := by linarith only [hh]
  have hs₀ := hs.frame.1
  have hr₀ := hs₀.trans_le hs.wide
  have h (k q : Site L) (hk : 𝚺 (k+q) ≠ 0) : gap (k+q) 0 ≤ 3*(R+16*s) :=
    le_of_not_gt (fun ha => hk ((Plateau.values hs).2.2 _ ha))
  obtain ⟨h₁,h₂⟩ := two_equal (σ:=𝚺) (fun o k q hk => coincide hr hz hw
    (by positivity : 0 ≤ 3*(R+16*s)) hh' (h k q hk) i j θ t u M M' o ψ) 𝑓
    (fun k => Tariff.band k*𝑓 k) μ (Tariff.low α B w)
  have h₃ := Beacon.route hr hα hy hu hB i j Z Z₀ 𝒴 𝒲 θ t μ V ψ
  dsimp only at h₁ h₂ h₃ ⊢
  unfold V at h₃
  rw [h₁] at h₃
  rw [Beacon.whole,low_add,low_add] at h₂
  linarith only [h₂,h₃]

end Conduit
end Moat
