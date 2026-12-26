module

public import Moat.LakeToll

/-! # Use a wider aperture only for the logarithmic cross term
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LakeTip
open Moat.Chords Moat.Cloud Moat.Across Moat.Spectral
open Moat.Dual Moat.Aperture Moat.Record Moat.Side Moat.Ascent Moat.Crest
variable {L N j n : ℕ} [NeZero L] {ψ : Wave (Site L)}
    {x z C H M R B δ d h t r θ τ α b a m ε ξ u v w A K μ : ℝ}
local notation "𝑉" => volume L
local notation "𝑆" => (x^4*volume L)
local notation "𝑨" => angular M x z
local notation "𝒆" => angular δ x z
local notation "𝒉" => depth H x z
local notation "𝒘" => Ascent.width x z
local notation "𝒓" => (R*x^2*z^2)


def regular (ψ : Wave (Site L)) (N : ℕ) (d h : ℝ) :=
  40000000000000000*√h*((h/d^2)*√(volume L)+(√d/d^2)*√N)*√N +
  320000000000000000 *
    ((12/d)*√(volume L) + (4/√h)*(√d/d^2)*√N)*√(kinetic ψ)

theorem split (ψ : Wave (Site L)) (N j : ℕ) (d h : ℝ) :
    Side.faceCost ψ N j d h = regular ψ N d h +
      (320000000000000000*600000000)*((j:ℝ)+1)*(√(kinetic ψ)*√N)/d^3 := by
  unfold Side.faceCost regular
  ring

theorem major (ψ : Wave (Site L)) (N : ℕ) (hd : 0 < d) (ht : d ≤ t) (hh : 0 < h) :
    regular ψ N t h ≤ Crest.faceCost ψ N d h := by
  have hp := hd.trans_le ht
  have he : √t/t^2 ≤ √d/d^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt hd.le,sq_sqrt hp.le]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le ht 3)
      (mul_pos hd hp).le]
  have hu : regular ψ N t h ≤ regular ψ N d h := by
    unfold regular
    gcongr
  refine hu.trans ?_
  have hz : 0 ≤ (320000000000000000:ℝ)*(200000/√√h)*(√N/d^2)*√(kinetic ψ) := by positivity
  unfold regular Crest.faceCost
  simp only [div_eq_mul_inv] at hz ⊢
  linarith only [hz]

end LakeTip
end Moat
