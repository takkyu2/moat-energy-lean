module

public import Moat.TrellisAnnuli
public import Moat.TrellisCenter

/-! # Cost of the weighted central difference at the actual blur
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Trellis
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {F : Site L → Site L → J → ℝ} {i : J}
open Moat.Track
variable {H : ℕ} {Z S R : Finset (Site L)}
open Moat.Spectral Moat.Dual Moat.Localized
variable {Y : Finset (Site L)} {U : Site L → J → ℝ}
    {W : Site L → Site L → J → ℝ} {a b D : ℝ}
variable {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)}
    {h E G : ℝ}
open Moat.Cloud

open Moat.Patchwork
variable {u τ T K ρ P Q X Y₁ : ℝ} {j m n : ℕ}
variable {I : Type} [Fintype I] {f : Bool → I → Site L → ℝ} {w : Bool → J → Site L → ℝ}
    {M : Family L Unit (Bool × I × J)}
local notation "𝑭" => couple f w
local notation "𝑪" => slope d X Y₁
local notation "𝑫" => (budget α B / d)
local notation "𝒕" => (4^n*τ)
local notation "𝒥" => (source (couple f w))
local notation "𝒜" => (target α (slope d X Y₁) h (couple f w))
local notation "𝒲" => (placed α (slope d X Y₁) u (couple f w) 8)
local notation "𝑉" => volume L

variable (hf : ∀ o, Packet d r X P B (f o)) (hw : ∀ o, Packet d r Y₁ Q B (w o))
    (he : Ends α η A f w) (hK : 1 ≤ K) (hdr : d ≤ r) (hr : r ≤ K^2*d) (hd : d ≤ 1/100)
    (hm : Free M) (hE : 0 ≤ E) (hn : bound N ψ h E)
    (p₀ : Widths L h u τ a b d j n m) (hψ : State .hard N ψ)
variable {φ ξ : Site L → ℝ}
local notation "𝔅" => baseCost L α B K E d (4^n*τ)
local notation "ℜ₀" => rate L α (budget α B/d) E u
local notation "𝔇" => bundle ψ M (source (couple f w)-placed α (slope d X Y₁) u (couple f w) 8)
include hf hw he hK hdr hr hd hm hE hn p₀ hψ

theorem middle_local (ht : τ ≤ t) (ht₀ : t ≤ 𝒕) :
    Side.Charged 𝔇 ψ (shell L t) ((𝔅+ℜ₀)*t) := by
  have hp : 0 ≤ 𝑫 := div_nonneg (budget_pos α (hf false).nonneg) (hf false).scale.le
  have hc := local_change (paired hf hw he) (crowded hf hw) hp (fixed_cost hf hw α)
    hψ hm hE hn p₀.start p₀.mesh p₀.small (p₀.blur hd) (p₀.reach.trans ht) (p₀.drift.trans ht)
  rw [add_mul]
  exact (center hf hw he hK hdr hr hd hm hE hn p₀ hψ (p₀.inside.trans ht) ht₀).gap (flip hc)

theorem middle_start :
    |level 𝔇 τ| ≤ 𝔅*h*√N + 8*𝔅*(√j*√(kinetic ψ)) + 8*ℜ₀*(√m*√(kinetic ψ)) := by
  have hp : 0 ≤ 𝑫 := div_nonneg (budget_pos α (hf false).nonneg) (hf false).scale.le
  have hx := change_inner (paired hf hw he) (crowded hf hw) hp (fixed_cost hf hw α)
    hm hE p₀.start p₀.mesh hψ hn p₀.small (p₀.blur hd) p₀.reach p₀.drift p₀.outer
  have hi := inner hf hw he hK hdr hr hd hm hE hn p₀ hψ
  rw [Spectral.level,rect_bundle_sub] at hx hi ⊢
  exact (abs_sub_le _ _ _).trans (add_le_add hi (by rwa [abs_sub_comm]))

theorem middle (hφ : Across.UnitMask φ) (hξ : Across.UnitMask ξ)
    (h₁ : ∀ k, height k ≤ a → φ k = 1)
    (h₂ : ∀ k, φ k ≠ 0 → height k ≤ 4*a)
    (h₃ : ∀ k q, height k ≤ τ → height q ≤ τ → 𝔇 k q ≠ 0 → ξ k * ξ q = 0) :
    |bill 𝔇 (joint φ ξ)| ≤
      16*(𝔅+ℜ₀)*(√n*√(kinetic ψ)) +
      (𝔅*h*√N + 8*𝔅*(√j*√(kinetic ψ)) + 8*ℜ₀*(√m*√(kinetic ψ))) := by
  have hp : 0 ≤ 𝑫 := div_nonneg (budget_pos α (hf false).nonneg) (hf false).scale.le
  have hs := gap_sym (source_sym (paired hf hw he) M ψ) (placed_sym α 𝑪 u 𝑭 8 M ψ)
  have hg := add_nonneg (base_pos L α 𝒕 (hf false).nonneg hK (hf false).scale hE)
    (rate_pos L α hp hE p₀.u_pos.le)
  have he₁ := weighted hs hg p₀.pos hφ hξ (fun k hk => (h₂ k hk).trans p₀.central)
    (fun k hk => h₁ k (hk.trans p₀.core)) h₃
    (fun t => middle_local (t:=t) hf hw he hK hdr hr hd hm hE hn p₀ hψ)
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans he₁)).trans
    (add_le_add le_rfl (middle_start hf hw he hK hdr hr hd hm hE hn p₀ hψ))

end Trellis
end Moat
