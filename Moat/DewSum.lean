module

public import Moat.DewLoad

/-! # Total cost of all near arcs in one orientation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dew
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan
open Moat.Ladder Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}


open Moat.Thicket
variable {μ G ρ K H x y z₀ ξ β ε : ℝ}
    {I : Type} [Fintype I] [Nonempty I]
local notation "𝑉" => volume L
local notation "𝒕" => selected r w τ
local notation "𝒄" => Ladder.count ψ h τ

theorem amount_sum (sc : Range L N j h r d w v α μ) (p : Thicket.Grid d α n)
    (hn : n ≤ j) (hψ : State .hard N ψ) (he : kinetic ψ ≤ h^2*N) :
    ∑ i : Fin n, amount ψ j h r d w μ (Fan.width d i) ≤ 100*μ*𝑉 := by
  have hr := sc.toScale.rpos
  have hd := sc.toScale.dpos
  have hv := volume_pos L
  have hw := sc.wpos
  have hμ := sc.mu
  have hl := mul_le_mul_of_nonneg_left (load_sum sc p hn hψ he) (sqrt_nonneg 𝑉)
  rw [←mul_assoc,mul_right_comm,mul_self_sqrt hv.le] at hl
  have h₁ : (∑ i : Fin n, (Ladder.count ψ h (Fan.width d i))^2)/(r*d) ≤ 64*μ*𝑉 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [Wheel.count_sum hψ sc.pos p.pos he n,sc.last]
  have h₂ : (√j+1)*√w*(∑ i : Fin n, √(√(Fan.width d i))) ≤ 3*μ := by
    linarith only [mul_le_mul_of_nonneg_left (fourth_sum p)
      (show 0 ≤ (√j+1)*√w by positivity),sc.front]
  have h₃ : √r*(∑ i : Fin n, √(Fan.width d i)) ≤ 3*μ := by
    linarith only [mul_le_mul_of_nonneg_left (sqrt_sum p) (sqrt_nonneg r),sc.area]
  have h₄ := mul_le_mul_of_nonneg_left (angle_sum p) hμ.le
  simp only [amount,sum_add_distrib,←sum_mul,←mul_sum,←sum_div]
  linarith only [hl,h₁,mul_le_mul_of_nonneg_right h₂ hv.le,
    mul_le_mul_of_nonneg_right h₃ hv.le,mul_le_mul_of_nonneg_right h₄ hv.le,
    mul_nonneg hμ.le hv.le]

end Dew
end Moat
