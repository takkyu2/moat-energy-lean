module

public import Moat.JuniperBill

/-! # The two linear tests of particles outside the tips
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Juniper
open Moat.Chords Moat.Across Moat.Spectral Moat.Side Moat.Aperture
variable {L N j : ℕ} [NeZero L] {ψ : Wave (Site L)}
    {x r s δ d h t A w ν κ J ξ θ α : ℝ}
local notation "𝑉" => volume L
local notation "𝑆" => edges L (16*δ^2) h

variable (p : Size ψ N ν κ)
include p

def leakage (ν ξ : ℝ) := √(ξ*(5*ν^2))
def contact (ν ξ A h : ℝ) := √(ξ*(96*A*h+ν^2))

omit p [NeZero L] in
theorem root {a b c : ℝ} (ha : a ≤ ξ*𝑉) (hb : b ≤ c*𝑉)
    (hb₀ : 0 ≤ b) (hξ : 0 ≤ ξ) :
    √(a*b) ≤ √(ξ*c)*𝑉 := by
  have hv : 0 ≤ 𝑉 := by unfold volume;positivity
  have hh := mul_le_mul ha hb hb₀ (by positivity)
  refine (sqrt_le_sqrt hh).trans_eq ?_
  rw [mul_mul_mul_comm,←sq,sqrt_mul' _ (sq_nonneg _),sqrt_sq hv]

theorem Size.leak (hl : escaped ψ N δ h ≤ ξ*𝑉) (hξ : 0 ≤ ξ) :
    Seam.missed ψ N δ h ≤ leakage ν ξ*𝑉 := by
  exact Juniper.root hl (show 5*(N:ℝ) ≤ 5*ν^2*𝑉 by linarith only [p.count])
    (by positivity) hξ

theorem Size.contact (hl : escaped ψ N δ h ≤ ξ*𝑉) (hξ : 0 ≤ ξ)
    (ha : 0 < A) (hh : 0 < h) :
    Meadow.charge ψ N δ A h ≤ Juniper.contact ν ξ A h*𝑉 := by
  have := volume_pos L
  exact Juniper.root hl (show 96*A*h*𝑉+N ≤ (96*A*h+ν^2)*𝑉 by linarith only [p.count])
    (by positivity) hξ

end Juniper
end Moat
