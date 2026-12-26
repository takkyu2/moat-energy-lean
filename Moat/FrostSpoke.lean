module

public import Moat.FrostRadial

/-! # Uniform control of the tilted-arc budget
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

theorem angular (_hθ : 0 < θ) (hθ' : θ ≤ τ) (ht : τ ≤ 1) : Spoke.angular θ τ ≤ 2 := by
  have h₁ : √τ ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one,by simpa using ht⟩
  have h₂ : √(θ/τ) ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one,by simpa using ((div_le_one p.angle).mpr hθ')⟩
  unfold Spoke.angular
  linarith

theorem rate (hn : √N ≤ ν*√𝑉) (hθ : 0 < θ) (hθ' : θ ≤ τ) (ht : τ ≤ 1) :
    𝑃*Spoke.rate L N r θ τ ≤ 3*𝑄*√𝑉 := by
  have hτ := p.angle
  have hr := p.scale
  have h₁ : 𝑃*√(𝑉/τ) ≤ 𝑄*√𝑉 := by
    rw [sqrt_div (volume_pos _).le,←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right p.low
      (show 0 ≤ √𝑉*√τ by positivity)]
  have hx := mul_le_mul (angular p hθ hθ' ht) hn (sqrt_nonneg _) (by norm_num)
  have hy := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx
    (by positivity : 0 ≤ r*τ)) (by positivity : 0 ≤ 𝑃)
  have hz := mul_le_mul_of_nonneg_right p.weight (sqrt_nonneg 𝑉)
  rw [Spoke.rate]
  simp only [div_eq_mul_inv] at h₁ hy hz ⊢
  linarith only [h₁,hy,hz]

theorem budget (hn : √N ≤ ν*√𝑉) (hh : 0 < h) (hθ : 0 < θ)
    (hθ' : θ ≤ τ) (ht : τ ≤ 1) (hc : count ψ h τ ≤ 4*√N) (hk : √j+1 ≤ K) :
    𝑃*Spoke.budget ψ N j h r θ τ ≤ 28*K*𝑭 := by
  have hv := p.pos
  have hd := p.root
  have hw := p.right
  have hτ := p.angle
  have hr := p.scale
  have hK : 1 ≤ K := by linarith only [hk,sqrt_nonneg ↑j]
  have hx : 𝑃*(count ψ h τ/(r*τ)) ≤ 4*𝑄*√𝑉 := by
    have ha := hc.trans (mul_le_mul_of_nonneg_left hn (by norm_num))
    have hy := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha
      (by positivity : 0 ≤ r*τ)) (by positivity : 0 ≤ 𝑃)
    have hz := mul_le_mul_of_nonneg_right p.weight (sqrt_nonneg 𝑉)
    simp only [div_eq_mul_inv] at hy hz ⊢
    linarith only [hy,hz]
  have hy : 𝑃*((√j+1)*Spoke.rate L N r θ τ+count ψ h τ/(r*τ)) ≤
      (7*K*𝑄)*√𝑉 := by
    have hz := mul_le_mul_of_nonneg_left (rate p hn hθ hθ' ht) (by positivity : 0 ≤ √j+1)
    have hc' : 0 ≤ 𝑄*√𝑉 := by positivity
    linarith only [hx,hz,mul_le_mul_of_nonneg_right hk hc',mul_le_mul_of_nonneg_right hK hc']
  have hk' : 0 < K := zero_lt_one.trans_le hK
  exact (product hn hv hh (by positivity)
    (show h*√N ≤ 4*h*√N by linarith only [show 0 ≤ h*√N by positivity])
    (by positivity) hy).trans_eq (by ring)

end Frost
end Moat
