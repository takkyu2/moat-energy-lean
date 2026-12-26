module

public import Moat.FrostLabel
public import Moat.FrostSpoke
public import Moat.FrostLog

/-! # Angular cancellation in the complete two-leg estimate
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

theorem logarithmic (hn : √N ≤ ν*√𝑉) (hh : 0 < h) (he : kinetic ψ ≤ h^2*N)
    (hs : 0 < σ) (hs' : σ ≤ τ/4) (ht : τ ≤ 1)
    (hρ : 1 < ρ) (hρ' : ρ ≤ 2) (hk : 0 < K) (hc : requirement σ ≤ K^2)
    (hl : (102*d*L)^2*occ ψ (univ \ S) ≤ 𝑉) :
    𝑃*Cedar.logarithmic ρ τ σ d S ψ ≤ K*𝑭 := by
  have hx := high hs hs' ht hρ hρ' hk hc hl
  have hτ := p.angle
  have hv := p.pos
  have hd := p.root
  have hw := p.right
  have hy : √(kinetic ψ) ≤ h*(ν*√𝑉) := by
    refine (sqrt_le_sqrt he).trans ?_
    rw [sqrt_mul (sq_nonneg h),sqrt_sq hh.le]
    exact mul_le_mul_of_nonneg_left hn hh.le
  have hz : 𝑃*(K*√(𝑉/τ)) ≤ K*(𝑄*√𝑉) := by
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    rw [sqrt_div (volume_pos _).le,←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right p.low (show 0 ≤ √𝑉*√τ by positivity)]
  rw [Cedar.logarithmic,←mul_assoc 2,←mul_assoc]
  refine (mul_le_mul ((mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 𝑃)).trans hz)
    hy (sqrt_nonneg _) (by positivity)).trans_eq ?_
  rw [show K*(𝑄*√𝑉)*(h*(ν*√𝑉)) = K*h*ν*𝑄*(√𝑉)^2 by ring,sq_sqrt (volume_pos _).le]
  ring

theorem price (hn : √N ≤ ν*√𝑉) (hh : 0 < h) (he : kinetic ψ ≤ h^2*N)
    (hs : 0 < σ) (hs' : σ ≤ τ/4) (ht : τ ≤ 1)
    (hρ : 1 < ρ) (hρ' : ρ ≤ 2) (hk : 0 < K) (hc : requirement σ ≤ K^2)
    (hl : (102*d*L)^2*occ ψ (univ \ S) ≤ 𝑉)
    (hθ : 0 < θ) (hθ' : θ ≤ τ) (hj : √j+1 ≤ K)
    (hz : count (Canopy.look o ψ) h τ ≤ 4*√N) :
    𝑃*Cedar.price ψ o N j θ τ r (r*τ) σ h t ρ d S ≤
      10^170*(K*𝑭+𝑇*𝑹) := by
  have h₁ := logarithmic p hn hh he hs hs' ht hρ hρ' hk hc hl
  have h₂ := axial p hn hh
  have h₃ := narrow p hn hh hs
  have h₄ := relabel p hn
  have h₅ := budget p hn hh hθ hθ' ht hz hj
  have h₆ := body p hn hh hz
  have hd := p.root
  have hv := p.pos
  have hw := p.right
  have hr := p.scale
  have hL := volume_pos L
  have hx : 0 ≤ 𝑭 := by positivity
  have hy := mul_le_mul_of_nonneg_right (show 1 ≤ K by linarith only [hj,sqrt_nonneg ↑j]) hx
  have hr' : 0 ≤ 𝑇*𝑹 := by positivity
  rw [Cedar.price,Canopy.price]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hx,hy,hr']

end Frost
end Moat
