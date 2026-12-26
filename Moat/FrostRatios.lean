module

public import Moat.FrostWidths

/-! # Cancellation of all negative powers of the band angle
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

theorem Widths.large : 𝑃 ≤ D*t := by
  have he := mul_le_mul_of_nonneg_right p.slope (sqrt_nonneg t)
  rwa [mul_assoc,mul_self_sqrt p.radial.le] at he

theorem Widths.tiny : √t ≤ w*D := by
  apply le_of_mul_le_mul_right _ (sqrt_pos.mpr p.radial)
  rw [mul_self_sqrt p.radial.le,mul_assoc]
  exact p.second.trans (mul_le_mul_of_nonneg_left p.slope p.right.le)

theorem Widths.flat : 𝑃 ≤ √r*τ := by
  have hh := mul_le_mul_of_nonneg_left (sqrt_le_sqrt p.first) (sqrt_nonneg τ)
  rwa [sqrt_mul p.scale.le,mul_left_comm (√τ) (√r),mul_self_sqrt p.angle.le] at hh

theorem Widths.large' : 𝑃 ≤ D*(r*τ) :=
  p.large.trans (mul_le_mul_of_nonneg_left p.first p.root)

theorem Widths.low : √t ≤ 𝑄 :=
  p.tiny.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right p.pos.le) p.root)

theorem Widths.high : ν*D ≤ 𝑄 :=
  mul_le_mul_of_nonneg_right (le_add_of_nonneg_left p.right.le) p.root

theorem Widths.count : ν/t ≤ D := (div_le_iff₀ p.radial).mpr (p.area.trans p.large)

theorem Widths.weight : 𝑃*(ν/(r*τ)) ≤ 𝑄 := by
  have hr := p.scale
  have ht := p.angle
  refine le_trans ?_ p.high
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right p.large' p.pos.le]

theorem Widths.shift : 𝑃*((w+ν)/t) ≤ 𝑄 := by
  have hw := p.right
  have hn := p.pos
  rw [←mul_div_assoc,div_le_iff₀ p.radial]
  linarith only [mul_le_mul_of_nonneg_right p.large (add_nonneg hw.le hn.le)]

theorem Widths.rank : 𝑃*(√(r*(3*(r*τ)))/(r*τ)+ν/(r*τ)) ≤ 3*𝑄 := by
  have hr := p.scale
  have ht := p.angle
  have he : √(r*(3*(r*τ))) ≤ 2*r*√τ := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow _ (√τ),sq_sqrt ht.le]
    linarith only [show 0 ≤ r^2*τ by positivity]
  have hf : 𝑃*(√(r*(3*(r*τ)))/(r*τ)) ≤ 2*√t := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 𝑃)).trans_eq ?_
    rw [show 𝑃*(2*r*√τ) = 2*√t*(r*(√τ)^2) by ring,sq_sqrt ht.le]
  rw [mul_add]
  linarith only [hf,p.weight,p.low]

end Frost
end Moat
