module

public import Moat.TrellisMiddle

/-! # Replacement by a total multiplier with only the two escaping legs retained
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

def charge (L N j n m : ℕ) (α A B K E d h u τ a b e : ℝ) :=
  let B₁ := baseCost L α B K E d (4^n*τ)
  let D := budget α B/d
  let R := rate L α D E u
  let O := outerCost L α A D E a b
  (16*(B₁+R)*(√n*√e) + (B₁*h*√N + 8*B₁*(√j*√e) + 8*R*(√m*√e))) +
    2*(4*O*(√m*√e))

theorem replace (hA : 0 ≤ A) (hφ : Across.UnitMask φ) (hξ : Across.UnitMask ξ)
    (h₁ : ∀ k, height k ≤ a → φ k = 1)
    (h₂ : ∀ k, φ k ≠ 0 → height k ≤ 4*a)
    (hb : ∀ k, ξ k ≠ 1 → height k ≤ b)
    (h₃ : ∀ k q, height k ≤ τ → height q ≤ τ → 𝔇 k q ≠ 0 → ξ k * ξ q = 0) :
    |bill (bundle ψ M 𝒥) (joint φ ξ) - bill (bundle ψ M 𝒲) (rest ξ)| ≤
      charge L N j n m α A B K E d h u τ a b (kinetic ψ) := by
  have hp : 0 ≤ 𝑫 := div_nonneg (budget_pos α (hf false).nonneg) (hf false).scale.le
  have h₄ := middle hf hw he hK hdr hr hd hm hE hn p₀ hψ hφ hξ h₁ h₂ h₃
  have h₅ := exterior (f:=omitLeg φ) (g:=omitLeg ξ) (paired hf hw he) (crowded hf hw)
    hp (fixed_cost hf hw α) hψ hm hE hn p₀.start p₀.mesh p₀.small (p₀.reach.trans p₀.core)
    (p₀.a_small hd) (p₀.drift.trans p₀.core) p₀.thin p₀.narrow p₀.fine hA
    (Vane.complement hφ) (Vane.complement hξ) (fun k hk => sub_eq_zero.mpr (h₁ k hk).symm)
    (fun k hk => hb k (fun he => hk (sub_eq_zero.mpr he.symm))) p₀.sky
  have h₆ := total_identity (placed_sym α 𝑪 u 𝑭 8 M ψ) (raw_kill hψ M _)
    (fun k hk => h₁ k ((hb k hk).trans p₀.narrow))
  rw [gap_bill] at h₄
  rw [←h₆,←sub_sub]
  refine (abs_sub ..).trans (add_le_add h₄ ?_)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left h₅ (by norm_num)

end Trellis
end Moat
