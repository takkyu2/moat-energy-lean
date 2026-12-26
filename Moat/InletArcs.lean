module

public import Moat.Inlet

/-! # A short starting interval inside every fixed angular cutoff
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

theorem arc (hδ : 0 < δ) (hδ' : 128*δ ≤ 1)
    (hα : 0 < α) (hα' : α ≤ 1/32) (hR : 0 < R₂) (hξ : 0 < ξ) (hη : 0 < η) :
    ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z →
      R₂*x^2*z^2 ≤ angular δ x z ∧ R₂*x^2*z^2 ≤ ξ*α ∧
      x*z ≤ 1/8000 ∧ ∃ n ≤ ⌈z^4⌉₊, ∃ d, 32*angular δ x z ≤ d ∧
      d ≤ 128*angular δ x z ∧ d ≤ x*z ∧ 2*d ≤ α/4 ∧ 2*d ≤ min η (1/2)/2 ∧
      Thicket.Grid d α n := by
  filter_upwards [Shoal.tiny (by decide : 1 < 100) hR hδ,
    Shoal.small (by decide : 1 < 100) (mul_pos hξ hα),
    Shoal.small (by decide : 1 < 100) (by norm_num : (0:ℝ)<1/8000),
    Shoal.small (by decide : 1 < 100) (show 0 < α/8 by positivity),
    Shoal.small (by decide : 1 < 100) (show 0 < min η (1/2)/4 by positivity),
    eventually_price (a:=1) hδ]
    with z hr hs ht he hu hv x p
  have hx := p.pos
  have hz := p.zpos
  have h₀ : 128*(angular δ x z) ≤ ((x*z)) := by
    rw [angular]
    linarith only [mul_le_mul_of_nonneg_right hδ' (mul_pos hx hz).le]
  have h₁ : ((x*z)) ≤ α/8 := by simpa using he x p
  have h₂ : ((R₂*x^2*z^2)) ≤ (angular δ x z) := by
    rw [angular]
    linarith only [mul_le_mul_of_nonneg_right (hr x p) (mul_pos hx hz).le]
  have hi := Crest.width_pos p hδ
  refine ⟨h₂,h₂.trans ((by linarith only [h₀,hi] : (angular δ x z) ≤ ((x*z))).trans
    (by simpa using hs x p)),by simpa using ht x p,?_⟩
  have h₃ : x^4 ≤ (angular δ x z) := by
    rw [angular]
    field_simp
    linarith only [hv,p.tiny,pow_le_of_le_one hx.le p.tiny (by decide : 3 ≠ 0)]
  obtain ⟨n,hn,d,hd,hd',hg⟩ := Shoal.arcs p hα hα' hδ h₃ (by linarith only [h₀,h₁,hi])
  have hf := hd'.trans h₀
  exact ⟨n,hn,d,hd,hd',hf,by linarith only [hf,h₁],by linarith only [hf,hu x p],hg⟩

end Inlet
end Moat
