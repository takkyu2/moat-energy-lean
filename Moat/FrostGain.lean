module

public import Moat.FrostRatios

/-! # Normalize the private creation gain by the available area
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

variable [Nonempty I]

theorem gain (ht₀ : selected r w τ = t) (hρ : 1 < ρ) (ha : 0 < a) (hb : 0 < b) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hg : 4*(1/b^2 + Mirror.fee I ρ * (B*128000) * ν^2 / a) ≤ G^2) :
    Thicket.gain I ρ a b B r w τ * ν ≤ G*𝑃 := by
  have ht := p.radial
  have hτ := p.angle
  have hn := p.pos
  have hf := Mirror.fee_pos I hρ
  apply le_of_sq_le_sq _ (by positivity)
  have hx := mul_le_mul_of_nonneg_right hg (sq_nonneg 𝑃)
  have hy := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le p.area 2)
    (by positivity : 0 ≤ 4*(1/b^2))
  rw [mul_pow (√τ),sq_sqrt hτ.le,sq_sqrt ht.le] at hx hy
  unfold Thicket.gain Reed.gain
  change (2 * √(1/b^2 + Mirror.fee I ρ * (B*(128000*τ*selected r w τ)) / a) * ν)^2 ≤ _
  rw [ht₀,mul_pow _ ν,mul_pow (2:ℝ),sq_sqrt (by positivity),mul_pow G,mul_pow (√τ),
    sq_sqrt hτ.le,sq_sqrt ht.le]
  simp only [div_eq_mul_inv] at hx hy ⊢
  linarith only [hx,hy]

end Frost
end Moat
