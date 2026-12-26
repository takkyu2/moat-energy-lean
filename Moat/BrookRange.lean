module

public import Moat.BrookPrice

/-! # Simultaneous small-arc bounds in the low-energy regime
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Brook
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


open Moat.LakeTip Moat.Shoal
local notation "𝜇" => (a*x*z)
local notation "𝑗" => ⌈z^4⌉₊
local notation "𝑋" => (x*z)

theorem range (hR : 8 ≤ R) (hH : 3 ≤ H) (ha : 0 < a)
    (h₁ : 6 ≤ a*√R) (h₂ : 3*√(√α) ≤ a) (h₃ : √R*√α ≤ a)
    (hδ : 0 < δ) :
    ∀ᶠ z : ℝ in atTop, ∀ x, Zone x z → ∀ L : ℕ, ∀ [NeZero L], 1 ≤ depth H x z*L →
      ∀ N (ψ : Wave (Site L)), Low ψ N C x z →
      ∀ d, angular δ x z ≤ d → d ≤ x*z →
      Dew.Range L N ⌈z^4⌉₊ (depth H x z) (R*x^2*z^2) d (Ascent.width x z)
        (√α*Ascent.width x z) α (a*x*z) := by
  have hr : 0 < R := by linarith
  have hh : 0 < H := by linarith
  filter_upwards [eventually_price (a:=H) hδ,eventually_price (a:=1) hδ,
    eventually_price (a:=2) (show 0 < a*R*δ by positivity),
    Shoal.tiny (by decide : 1 < 100) (show 0 < 10^50*R by positivity) hδ,
    Shoal.tiny (by decide : 1 < 100) (pow_pos hr 2) (pow_pos hδ 3),
    Shoal.tiny (by decide : 9 < 100) (pow_pos hr 2) zero_lt_one,
    Shoal.tiny (by decide : 9 < 100) (show 0 < 4*R^2*√R by positivity) (mul_pos hh ha)]
    with z ht h₀ hu hs hv hw hf x p L _ hL N ψ hψ d he hd
  obtain ⟨g₁,g₂,g₃,g₄⟩ := price hψ hR ha h₁ h₂ h₃
  have hx := p.pos
  have hz := p.zpos
  exact ⟨scale p hR hH hδ ht (by simpa using hs x p) (by simpa using hv x p)
      h₀ (hw x p) he hd hL,by positivity,
    hψ.count.trans (mul_le_mul_of_nonneg_right (span p hR).2 (volume_pos L).le),
    g₁,g₂,g₃,g₄,last hψ hR ha he hδ hu,shift p hr (hf x p)⟩

theorem energy (p : Low ψ N C x z) (hN : 𝑆/2 ≤ N) (hh : 2*C^2 ≤ H^2) :
    kinetic ψ ≤ 𝒉^2*N := by
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  refine p.ke.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hN (sq_nonneg _)))
  rw [depth]
  field_simp
  linarith only [hh]

theorem bill (p : Zone x z) (hl : b*H*a ≤ m) :
    b*(𝒉*𝜇*𝑉) ≤ m*x^4*𝑉 := by
  have hz := p.zpos
  have hv := volume_pos L
  rw [show 𝒉*𝜇 = H*a*x^4 by rw [depth];field_simp]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hl
    (show 0 ≤ x^4*𝑉 by positivity)

end Brook
end Moat
