module

public import Moat.FrostRank

/-! # The angular relabelling loss after exchange
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Frost
open Moat.Chords Moat.Spectral Moat.Ladder
variable {L N j n : ℕ} [NeZero L] {I : Type} [Fintype I] {S : Finset (Site L)}
    {ψ : Wave (Site L)} {o : Bool}
    {θ τ r w σ α ν t D ρ a b B h d G K δ u e R y h₀ : ℝ}
local notation "𝑉" => volume L
local notation "𝑃" => (√τ*√t)
local notation "𝑄" => ((w+ν)*D)
local notation "𝑇" => (ν*𝑉)
local notation "𝑭" => (h*𝑇*𝑄)
local notation "𝑹" => (r*√r*(r+ν))

variable (p : Widths r w σ τ t ν D)
include p

theorem relabel (hn : √N ≤ ν*√𝑉) :
    𝑃*Canopy.loss L N r (r*(1/4)) τ ≤ 150000*𝑇*𝑹 := by
  have hr := p.scale
  have ht := p.angle
  have hv := p.pos
  have h₁ : 𝑃*(r/τ) ≤ r*√r := by
    rw [←mul_div_assoc,div_le_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_right p.flat hr.le]
  have h₂ : Relay.rankFee L r (r*(1/4)) N ≤ (r+ν)*√𝑉 := by
    refine (rank hn hr (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) (sqrt_nonneg _)
    exact sqrt_le_iff.mpr ⟨hr.le,by linarith only [sq_nonneg r]⟩
  have h₃ := mul_le_mul h₂ hn (sqrt_nonneg _) (by positivity)
  have h₄ := mul_le_mul h₁ h₃ (by unfold Relay.rankFee;positivity) (by positivity)
  rw [show (r+ν)*√𝑉*(ν*√𝑉) = (r+ν)*ν*(√𝑉)^2 by ring,sq_sqrt (volume_pos _).le] at h₄
  unfold Canopy.loss
  simp only [div_eq_mul_inv] at h₄ ⊢
  linarith only [h₄]

end Frost
end Moat
