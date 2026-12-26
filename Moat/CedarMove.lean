module

public import Moat.CedarCost
public import Moat.CedarSlice

/-! # Moving the second leg first keeps the small axial area
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cedar

open Moat.Chords Moat.Pane Moat.Spectral Moat.Across Moat.Shear Moat.EdgeMask
open Moat.Tray Moat.Cloud
variable {L N j : ℕ} [NeZero L] {Z X S : Finset (Site L)} {k p q i : Site L}
    {θ τ r b d u σ h t e R α η a c ε : ℝ} {o : Bool}
    {f g₀ : Site L → ℝ} {H F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)}
local notation "𝑉" => volume L
local notation "𝒳" => Cloud.part L u
local notation "𝒵" => pieces L r
local notation "𝚫" => (2*((6:ℕ):ℝ)*u)

variable {n : ℕ} (s : Layout L θ τ r b u σ)
local notation "𝒟" => strip L θ σ b
local notation "𝒜" => high L θ u σ b
local notation "𝓕" => front L r τ b o
local notation "𝓗" => smooth L r τ b u o
local notation "𝜈" => sleeve L θ u σ

local notation "𝓔" => mismatch L θ u σ b
local notation "𝓓" => (front L r τ b o - smooth L r τ b u o)
local notation "𝓑" => shell L (3*b)

open Moat.Dual Moat.Localized Moat.Record
variable {A B w : ℝ} {M : Family L Unit (Site L)}
local notation "𝚵" => Relay.rankFee L r (3*b) N
local notation "𝑬" => (h*√N)
local notation "𝚪" => (10^8*𝚵*(𝑬/b))

local notation "𝓣" => front L r τ t o
local notation "𝓝" => Relay.rankFee L r (3*σ) N

include s

theorem narrow_layer : Ribbon.Layer L r (3*σ) := by
  have h₁ := s.layer
  exact ⟨by linarith only [s.pos],by linarith only [h₁.le,s.depth],s.short,
    s.mesh.trans (mul_le_mul_of_nonneg_right (by linarith only [s.pos]) (Nat.cast_nonneg _))⟩

omit s in
theorem sub_front (ht : t ≤ b) :
    𝓕-𝓣 = fun i => cut (shell L b \ shell L t) (Screen.front 𝒵 (outer τ o) i) := by
  rw [front_eq,front_eq]
  exact funext (fun _ => Relay.step_mask L _ ht)

theorem move (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N) (hh : 0 < h)
    (hm : Free M) (ht : 0 < t) (ht' : t ≤ b) :
    |line M ψ 𝜈 𝓕-line M ψ 𝜈 𝓣| ≤ 10^8*𝓝*(𝑬/t) := by
  have h₁ : ∀ i k, (𝓕-𝓣) i k ≠ 0 → t < height k ∧ gap k i ≤ 15*r := by
    intro i k hk
    rw [sub_front ht'] at hk
    change cut _ _ k ≠ 0 at hk
    rw [cut] at hk
    split at hk
    next h =>
      exact ⟨lt_of_not_ge (fun he => (mem_sdiff.mp h).2 ((shell_iff ..).mpr he)),
        by linarith only [live s.frame hk,s.frame.1]⟩
    contradiction
  have h₂ : Ribbon.Bounded 𝒵 (univ \ shell L t) 1 (𝓕-𝓣) := by
    refine ⟨fun k _ => few s k (fun i h => (h₁ i k h).2),?_⟩
    intro i k _
    rw [sub_front ht']
    simp only [cut]
    split
    · exact front_size s.frame (outer_unit (s.frame.1.trans_le s.side) o) i k
    rw [abs_zero];positivity
  have h₃ : Ribbon.Short r (univ \ shell L t) (𝓕-𝓣) := by
    intro i k _ he
    linarith only [(h₁ i k he).2,s.frame.1]
  have h₄ : line M ψ 𝜈 (𝓕-𝓣) = line M ψ 𝜈 𝓕-line M ψ 𝜈 𝓣 := Canopy.line_sub ..
  rw [←h₄]
  simpa only [mul_one] using right hψ he hh ht (narrow_layer s) s.frame hm zero_le_one
    zero_le_one (fun _ hk => sleeve_live s hk) (fun i k hk => (h₁ i k hk).1)
    (fun k => (abs_of_nonneg (sleeve_unit s k).1).trans_le (sleeve_unit s k).2) h₂ h₃

end Cedar
end Moat
