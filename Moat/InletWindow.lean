module

public import Moat.InletMesh

/-! # Choose the finite windows at a common crossing radius
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Inlet
open Moat.Chords Moat.Cloud Moat.Across Moat.Spectral
open Moat.Dual Moat.Aperture Moat.Record Moat.Side Moat.Ascent Moat.Crest
variable {L N j n : ℕ} [NeZero L] {ψ : Wave (Site L)}
    {x z C H M R B δ d h t r θ τ α b a m ε ξ u v w A K μ : ℝ}
local notation "𝑉" => volume L
local notation "𝑆" => (x^4*volume L)
local notation "𝑨" => angular M x z
local notation "𝒆" => angular δ x z
local notation "𝒉" => depth H x z
local notation "𝒘" => Ascent.width x z
local notation "𝒓" => (R*x^2*z^2)


open Moat.LakeTip Moat.Contour
variable {C₀ R₀ R₁ R₂ B₀ γ κ ρ ρ₀ τ₀ Λ D F β β₀ c g η : ℝ}
    {I : Type} [Fintype I] [Nonempty I]

open Moat.Harbor Moat.Axial
local notation "𝒗" => (K*x^2*z^2)
local notation "𝑟" => (R₂*x^2*z^2)
local notation "𝒔" => (R*x^2*z^2)
local notation "𝒖" => (Λ*Ascent.width x z)
local notation "𝒕" => (√α*Ascent.width x z)
local notation "𝑋" => (x*z)
local notation "𝑩" => (B₀*Ascent.width x z)
local notation "𝒊" => (Ascent.inner x z)

theorem crossing (hn : 1 ≤ n) (hn' : 150000 ≤ n*ξ) (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (hv : 0 < v) (hl : 1 ≤ v*L) (hr : r = 100*(32*n)*v) (hr' : r ≤ 1/8000) :
    ∃ R₀, Plateau.Window v R₀ ξ (pieces L v) ∧
      v ≤ R₀+16*v ∧ 100*(R₀+16*v) ≤ r ∧
      ((disk L (R₀+16*v)).card:ℝ) ≤ Reed.price (32*n)*(pieces L v).card := by
  have h₀ : 100*(2*Plateau.shellRadius v n) = r := by
    rw [hr,Plateau.shellRadius];ring
  have hs : Plateau.shellRadius v n ≤ 1/20 := by linarith only [hr',h₀]
  obtain ⟨R₀,hR,hR',hw⟩ := Plateau.window L hn hn' hξ hξ' hv hs hl
  have h₁ := Plateau.radius_le hn hv
  have h₂ : v ≤ R₀+16*v := by linarith only [hv,h₁,hR]
  refine ⟨R₀,hw,h₂,by linarith only [hR',h₀],
    Reed.spread (Pane.frame hv (h₁.trans hs) hl) hl h₂ ?_ ?_⟩
  · unfold Plateau.shellRadius at hR'
    linarith only [hR']
  linarith only [hR',hs]

theorem windows {s : ℝ} (hs : 0 < s) (hs' : s ≤ r) (hr : r ≤ 1/8000) (hl : 1 ≤ s/16*L) :
    Pane.Frame (s/16) (pieces L (s/16)) ∧ Pane.Frame s (pieces L s) ∧
    Admissible (8*r) (pieces L (8*r)) ∧ Pane.Frame r (pieces L r) ∧
    1 ≤ s*L ∧ 1 ≤ r*L := by
  have he := hs.trans_le hs'
  have h₁ := hl.trans (mul_le_mul_of_nonneg_right (show s/16 ≤ s by linarith) (Nat.cast_nonneg L))
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg L))
  exact ⟨Pane.frame (by positivity) (by linarith) hl,Pane.frame hs (by linarith) h₁,
    Cloud.admissible (by positivity) (by linarith)
      (h₂.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg L))),
    Pane.frame he (by linarith) h₂,h₁,h₂⟩

end Inlet
end Moat
