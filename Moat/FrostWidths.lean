module

public import Moat.BowerSum

/-! # A common radial cost after multiplication by the area gain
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

structure Widths (r w σ τ t ν D : ℝ) : Prop where
  pos : 0 < ν
  angle : 0 < τ
  radial : 0 < t
  scale : 0 < r
  right : 0 < w
  root : 0 ≤ D
  area : ν ≤ √τ*√t
  first : t ≤ r*τ
  second : t ≤ w*√τ
  thin : √(r*σ) ≤ w
  slope : √τ ≤ D*√t

theorem widths (p : Cedar.Bands L θ r u σ w d e R δ h₀ y h α)
    (hθ : 8*θ ≤ τ) (hα : τ ≤ α) (hn : 0 < ν) (ha : ν^2 ≤ r*θ^2)
    (hd : 0 ≤ D) (h₁ : 1 ≤ r*D^2) (h₂ : √α ≤ w*D^2) :
    Widths r w σ τ (selected r w τ) ν D := by
  have hs := p.slice hθ hα
  have ht := p.step.trans_le (p.lower hθ)
  have hp := hs.tau
  have hr := hs.rpos
  have he := hs.dpos
  have hw : 0 < w := lt_of_lt_of_le (by positivity) p.cut
  refine ⟨hn,hp,ht,hr,hw,hd,?_,min_le_left ..,min_le_right ..,
    (sqrt_le_iff.mpr ⟨hw.le,p.low⟩),?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hp.le,sq_sqrt ht.le]
    have hh := hs.ratio
    have hτ : r*θ ≤ selected r w τ := by
      refine le_min (mul_le_mul_of_nonneg_left hh hr.le) ?_
      rw [show r*θ = r*√θ*√θ by rw [mul_assoc,mul_self_sqrt he.le]]
      exact mul_le_mul p.cut (sqrt_le_sqrt hh) (sqrt_nonneg _) hw.le
    exact ha.trans ((show r*θ^2 = θ*(r*θ) by ring).trans_le
      (mul_le_mul hh hτ (by positivity) hp.le))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt hp.le,mul_pow D,sq_sqrt ht.le]
  unfold selected
  rcases le_total (r*τ) (w*√τ) with hz|hz
  · rw [min_eq_left hz]
    linarith only [mul_le_mul_of_nonneg_right h₁ hp.le]
  rw [min_eq_right hz]
  have hb := mul_le_mul_of_nonneg_right ((sqrt_le_sqrt hα).trans h₂) (sqrt_nonneg τ)
  rw [mul_self_sqrt hp.le] at hb
  linarith only [hb]

end Frost
end Moat
