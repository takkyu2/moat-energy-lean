module

public import Moat.LakeSeries

/-! # Numerical conditions for the bound at the center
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


def allowance (C H : ℝ) := 100000*C^2/H^2

structure Sizes (C H M R B δ b z : ℝ) : Prop where
  deep : 1 ≤ H
  major : 1 ≤ M
  wide : 8 ≤ R
  far : 1 ≤ B
  small : 0 < b
  pos : 0 < δ
  cap : δ ≤ 1
  slip : (96*M*H+10)*allowance C H ≤ b^2
  toll : C^2*M ≤ b^2*H
  radial : C ≤ b*H
  logterm : C ≤ b*M^3
  transfer : C ≤ b*√(R/8)
  beyond : C^2 ≤ b^2*B
  remainder : slopeCost 1 C H ≤ b*z
  inner : C ≤ b*δ*z
  lower : H ≤ b^2*δ*z
  endpt : H ≤ b*z

theorem below (p : Low ψ N C x z) (e : Sizes C H M R B δ b z) :
    Spectral.cost ψ (B*𝒘) ≤ b*𝑆 := by
  have hw := p.toZone.width_pos
  exact shell p (mul_pos (zero_lt_one.trans_le e.far) hw) e.small
    ((mul_le_mul_of_nonneg_right e.beyond hw.le).trans_eq (mul_assoc ..))

theorem basic (_p : Zone x z) (e : Sizes C H M R B δ b z) : 𝒆^2 ≤ 𝒓 := by
  have hh : δ^2 ≤ R := (pow_le_one₀ e.pos.le e.cap).trans (by linarith only [e.wide])
  rw [angular,mul_pow,mul_pow]
  gcongr

theorem leak (p : Low ψ N C x z) (e : Sizes C H M R B δ b z)
    (hl : escaped ψ N 𝒆 𝒉 ≤ allowance C H*𝑆) :
    Meadow.charge ψ N 𝒆 𝑨 𝒉 ≤ b*𝑆 ∧ Seam.missed ψ N 𝒆 𝒉 ≤ b*𝑆 := by
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  have hb := e.small
  have hu := zero_lt_one.trans_le e.major
  have ht := zero_lt_one.trans_le e.deep
  have he : 𝑨*𝒉 = M*H*x^4 := by rw [angular,depth];field_simp
  have h₀ : 0 ≤ allowance C H := by unfold allowance;positivity
  have hf : 0 ≤ 𝑆 := by positivity
  have hn : (N:ℝ) ≤ 2*𝑆 := p.count.trans_eq (mul_assoc ..)
  have hg {a : ℝ} (ha : 0 ≤ a) (hh : a ≤ (96*M*H+10)*𝑆) :
      √(escaped ψ N 𝒆 𝒉 * a) ≤ b*𝑆 := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,(mul_le_mul hl hh ha (by positivity)).trans ?_⟩
    linarith only [mul_le_mul_of_nonneg_right e.slip (sq_nonneg 𝑆)]
  have hA := Crest.width_pos p.toZone hu
  have hh := depth_pos p.toZone e.deep
  constructor
  · exact hg (by positivity) (by linarith only [hf,hn,congrArg (· * 𝑉) he])
  exact hg (by positivity) (by linarith only [hn,show 0 ≤ M*H*𝑆 by positivity])

end LakeTip
end Moat
