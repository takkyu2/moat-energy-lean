module

public import Moat.TrellisReplace
public import Moat.ReceiverFold
public import Moat.PatchRead

/-! # Evaluation of the averaged total multiplier in the original record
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

open Moat.Mirror
variable {H₁ : Type} [Fintype H₁] {ω : ℝ} {φ ξ : Site L → ℝ}
    {T₀ : Site L → (Bool × I) × J → Op H₁ (Site L)}
    {F₀ : Site L → Site L → Bool × I × J → ℝ}

theorem fold_run (Z : Finset (Site L)) (W : Site L → Bool × I × J → ℝ) (n : ℕ) :
    Receiver.fold (Tray.run Z W n) = Tray.run Z (Receiver.fold W) n := by
  funext p i
  simp only [Receiver.fold,Tray.expand]

theorem read (ω α C u G : ℝ) (T₀ : Site L → (Bool × I) × J → Op H₁ (Site L))
    (F₀ : Site L → Site L → Bool × I × J → ℝ) (ψ : Wave (Site L)) (H : Square L) :
    bill (bundle ψ (pack ω G (Receiver.flat T₀)) (placed α C u F₀ 8)) H =
      (√G)⁻¹ * Orbit.test ω (Tray.run (part L u) (Receiver.fold (lift α C F₀)) 8) T₀ H ψ := by
  rw [show (8:ℕ) = 7+1 from rfl,placed,step_eq]
  conv_rhs => rw [Tray.run,←fold_run,←Receiver.fold_test]
  simp only [bill,Fringe.read,Orbit.test,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem before (hd : 4*a ≤ d) (h₂ : ∀ k, φ k ≠ 0 → height k ≤ 4*a)
    (hc : ∀ k q i, F₀ k q i = joint φ ξ k q * 𝑭 k q i) :
    bill (bundle ψ M 𝒥) (joint φ ξ) = Spectral.level (bundle ψ M (source F₀)) d := by
  have he (k q : Site L) : bundle ψ M (source F₀) k q =
      joint φ ξ k q * bundle ψ M 𝒥 k q := by
    simp only [bundle,source,hc,mul_sum,mul_assoc]
  rw [Spectral.level,rect,bill,←sum_subset (subset_univ (shell L d))]
  · refine sum_congr rfl fun k _ => ?_
    rw [←sum_subset (subset_univ (shell L d))]
    · exact sum_congr rfl fun q _ => (he k q).symm
    intro q _ hq
    have h : φ q = 0 := not_ne_iff.mp fun hv => hq (mem_shell.mpr ((h₂ q hv).trans hd))
    simp [joint,h]
  intro k _ hk
  have h : φ k = 0 := not_ne_iff.mp fun hv => hk (mem_shell.mpr ((h₂ k hv).trans hd))
  simp [joint,h]

theorem vanishing (h : ∀ k q, height k ≤ τ → height q ≤ τ → ξ k * ξ q ≠ 0 →
    𝑭 k q = 0 ∧ Tray.run (part L u) (lift α 𝑪 𝑭) 8 (k+q) = 0) :
    ∀ k q, height k ≤ τ → height q ≤ τ →
    bundle ψ M (𝒥-𝒲) k q ≠ 0 → ξ k * ξ q = 0 := by
  intro k q hk hq hn
  by_contra hv
  obtain ⟨h₁,h₂⟩ := h k q hk hq hv
  exact hn (by simp [bundle,source,placed,Lens.raw,h₁,h₂])

end Trellis
end Moat
