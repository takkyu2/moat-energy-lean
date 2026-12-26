module

public import Moat.WillowBand

/-! # Low kinetic energy at the density and angular scales
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LakeTip
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral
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


structure Low (ψ : Wave (Site L)) (N : ℕ) (C x z : ℝ) : Prop extends Zone x z where
  hard : State .hard N ψ
  count : (N:ℝ) ≤ 2*x^4*volume L
  coeff : 0 < C
  ke : kinetic ψ ≤ C^2*(x^10/z^2)*volume L

theorem Low.spin (p : Low ψ N C x z) (o : Bool) : Low (Canopy.look o ψ) N C x z :=
  ⟨p.toZone,Canopy.state p.hard o,p.count,p.coeff,by rw [Canopy.energy];exact p.ke⟩

theorem Low.particles (p : Low ψ N C x z) : √N ≤ 2*x^2*√𝑉 :=
  (roots p.toZone p.coeff p.count p.ke).1

theorem Low.kin (p : Low ψ N C x z) : √(kinetic ψ) ≤ C*x^5/z*√𝑉 :=
  (roots p.toZone p.coeff p.count p.ke).2

theorem Low.root (p : Low ψ N C x z) : √(kinetic ψ)*√𝑉 ≤ C*x^5/z*𝑉 :=
  (mul_le_mul_of_nonneg_right p.kin (sqrt_nonneg _)).trans_eq (by
    rw [mul_assoc,mul_self_sqrt (volume_pos L).le])

theorem Low.product (p : Low ψ N C x z) : √(kinetic ψ)*√N ≤ 2*C*x^7/z*𝑉 := by
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  have hc := p.coeff
  refine (mul_le_mul p.kin p.particles (sqrt_nonneg _) (by positivity)).trans_eq ?_
  linear_combination (2*C*x^7/z)*sq_sqrt hv.le

theorem shell (p : Low ψ N C x z) (ht : 0 < t) (hb : 0 < b)
    (he : C^2*𝒘 ≤ b^2*t) : Spectral.cost ψ t ≤ b*𝑆 := by
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  rw [Spectral.cost,sqrt_le_iff,div_le_iff₀ ht]
  refine ⟨by positivity,(mul_le_mul_of_nonneg_left p.ke hv.le).trans ?_⟩
  rw [Ascent.width] at he
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ x^8*𝑉^2)]

end LakeTip
end Moat
