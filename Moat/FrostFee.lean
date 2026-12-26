module

public import Moat.FrostWidths

/-! # A scale-free estimate for both radial truncations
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

variable {A C q X H F : ℝ}

omit [NeZero L] in
theorem population (hn : (N:ℝ) ≤ ν^2*𝑉) (hv : 0 < ν) :
    √N ≤ ν*√𝑉 := (sqrt_le_sqrt hn).trans_eq (by rw [sqrt_mul (sq_nonneg _),sqrt_sq hv.le])

theorem product (hn : √N ≤ ν*√𝑉) (_hv : 0 < ν) (hh : 0 < h)
    (hx : 0 ≤ X) (ha : A ≤ 4*h*√N) (ha' : 0 ≤ A)
    (hf : C*F ≤ X*√𝑉) : C*(A*F) ≤ 4*h*𝑇*X := by
  have h₁ := ha.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  rw [mul_left_comm]
  refine ((mul_le_mul_of_nonneg_left hf ha').trans (mul_le_mul_of_nonneg_right h₁ (by positivity))).trans_eq ?_
  rw [show 4*h*(ν*√𝑉)*(X*√𝑉) = 4*h*ν*X*(√𝑉)^2 by ring,sq_sqrt (volume_pos _).le]
  ring

theorem fee (hn : √N ≤ ν*√𝑉) (hv : 0 < ν) (hh : 0 < h)
    (hx : 0 ≤ X) (hc : 0 ≤ C) (ha : A ≤ 4*h*√N) (ha' : 0 ≤ A)
    (hb : B ≤ 4*√N) (ht : 0 < t) (hq : 0 < q)
    (h₁ : C*(√q/√t) ≤ X) (h₂ : C*(ν/t) ≤ X) :
    C*Ladder.fee L q A B t ≤ 20*h*𝑇*X := by
  have hh' : C*(√(q*𝑉)/√t+B/t) ≤ (5*X)*√𝑉 := by
    rw [mul_add,sqrt_mul hq.le]
    have hy := hb.trans (mul_le_mul_of_nonneg_left hn (by norm_num))
    have hz := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hy ht.le) hc
    have h₃ := mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg 𝑉)
    have h₄ := mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg 𝑉)
    simp only [div_eq_mul_inv] at hz h₃ h₄ ⊢
    linarith only [hz,h₃,h₄]
  exact (product hn hv hh (by positivity) ha ha' hh').trans_eq (by ring)

end Frost
end Moat
