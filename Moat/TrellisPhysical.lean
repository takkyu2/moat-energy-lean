module

public import Moat.TrellisRead

/-! # The full replacement estimate in the physical normalization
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
variable {H₁ : Type} [Fintype H₁] [Nonempty H₁] {ω : ℝ} {φ ξ : Site L → ℝ}
    {T₀ : Site L → (Bool × I) × J → Op H₁ (Site L)}
    {F₀ : Site L → Site L → Bool × I × J → ℝ}

theorem physical (hf : ∀ o, Packet d r X P B (f o)) (hw : ∀ o, Packet d r Y₁ Q B (w o))
    (he : Ends α η A f w) (hK : 1 ≤ K) (hdr : d ≤ r) (hr : r ≤ K^2*d) (hd : d ≤ 1/100)
    (hE : 0 ≤ E) (hn : bound N ψ h E)
    (p₀ : Widths L h u τ a b d j n m) (hψ : State .hard N ψ)
    (hA : 0 ≤ A) (hφ : Across.UnitMask φ) (hξ : Across.UnitMask ξ)
    (h₁ : ∀ k, height k ≤ a → φ k = 1)
    (h₂ : ∀ k, φ k ≠ 0 → height k ≤ 4*a)
    (hb : ∀ k, ξ k ≠ 1 → height k ≤ b)
    (h₃ : ∀ k q, height k ≤ τ → height q ≤ τ → ξ k * ξ q ≠ 0 →
      𝑭 k q = 0 ∧ Tray.run (part L u) (lift α 𝑪 𝑭) 8 (k+q) = 0)
    (hc : ∀ k q i, F₀ k q i = joint φ ξ k q * 𝑭 k q i)
    (hω : 1 < ω) (hG : 0 < G)
    (hi : ∀ y j, idle ω (T₀ y j))
    (hT : ∀ y v, ∑ j, ‖T₀ y j v‖^2 ≤ G*‖v‖^2) :
    |score ω d (Receiver.flat T₀) F₀ ψ -
      Orbit.test ω (Tray.run (part L u) (Receiver.fold (lift α 𝑪 𝑭)) 8) T₀ (rest ξ) ψ| ≤
      √G*charge L N j n m α A B K E d h u τ a b (kinetic ψ) := by
  have hm := Fringe.free (T:=Receiver.flat T₀) hω hG (fun y j => hi y ((j.1,j.2.1),j.2.2))
    (fun y v => (Receiver.flat_sum T₀ y v).trans_le (hT y v))
  have hx := Trellis.replace hf hw he hK hdr hr hd hm hE hn p₀ hψ hA hφ hξ h₁ h₂ hb
    (vanishing h₃)
  rw [before (p₀.central.trans p₀.edge) h₂ hc,score_eq,read,←mul_sub,abs_mul,
    abs_of_pos (by positivity : 0 < (√G)⁻¹)] at hx
  exact (inv_mul_le_iff₀ (by positivity : 0 < √G)).mp hx

end Trellis
end Moat
