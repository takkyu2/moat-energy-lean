module

public import Moat.LakeFace

/-! # Uniform decay of the cross-axis cost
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


theorem wider (p : Low ψ N C x z) (hH : 1 ≤ H) (hM : 1 ≤ M)
    (hb : 0 < b) (hc : C ≤ b*M^3) (hj : (j:ℝ)+1 ≤ 5*z^4)
    (hl : slopeCost 1 C H ≤ b*z) :
    Side.faceCost ψ N j 𝑨 𝒉 ≤ 10^28*b*𝑆 := by
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  have hu := zero_lt_one.trans_le hM
  have ha := Crest.width_pos p.toZone hu
  have ht : angular 1 x z ≤ 𝑨 := by unfold angular;gcongr
  have hf := (major ψ N (Crest.width_pos p.toZone zero_lt_one) ht (depth_pos p.toZone hH)).trans
    (face_price p.toZone hH zero_lt_one le_rfl p.coeff p.count p.ke)
  have he : regular ψ N 𝑨 𝒉 ≤ b*𝑆 :=
    hf.trans ((mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq (by field_simp))
  have h₀ : ((j:ℝ)+1)*(√(kinetic ψ)*√N)/𝑨^3 ≤ 10*b*𝑆 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul hj p.product (by positivity)
      (by positivity)) (by positivity)).trans ?_
    rw [angular]
    field_simp
    linarith only [hc]
  rw [split,mul_assoc (320000000000000000*600000000:ℝ),mul_div_assoc]
  linarith only [he,h₀,show 0 ≤ b*𝑆 by positivity]

end LakeTip
end Moat
