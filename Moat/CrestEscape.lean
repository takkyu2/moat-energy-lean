module

public import Moat.CrestSlope

/-! # Error budget for the complement of the four axial tips
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Crest
open Moat.Chords Moat.Side Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v D : ℝ}
open Moat.Spectral Moat.Localized Moat.Dual
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R : Finset (Site L)}
    {a b c e r h : ℝ}
open Moat.Ascent
variable {x z C H δ θ m : ℝ}
local notation "𝑑" => angular δ x z
local notation "𝑡" => depth H x z
local notation "𝑉" => volume L
local notation "𝑠" => (x^4/z*volume L)
def fixedPart (δ C H : ℝ) := 30720*C*√δ + 81920*δ*H + 25761*C^2/H^2

def restPart (δ C H : ℝ) := 64*slopeCost δ C H + 11520*C/δ

theorem radial (p : Zone x z) (hH : 1 ≤ H) (hk : kinetic ψ ≤ C^2*(x^10/z^2)*𝑉) :
    kinetic ψ/𝑡^2 ≤ C^2/H^2*x^4*𝑉 := by
  have hx := p.pos
  have hz := p.zpos
  have hh := zero_lt_one.trans_le hH
  refine (div_le_div_of_nonneg_right hk (sq_nonneg _)).trans_eq ?_
  rw [depth]
  field_simp

theorem angular_cost (p : Zone x z) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hc : 0 < C) (hk : kinetic ψ ≤ C^2*(x^10/z^2)*𝑉) :
    cost ψ 𝑑 ≤ C/δ*𝑠 := by
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  have hw := width_pos p hd
  rw [cost,sqrt_le_iff]
  refine ⟨by positivity,(div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk hv.le) hw.le).trans ?_⟩
  rw [angular]
  field_simp
  exact (mul_le_of_le_one_right p.pos.le hd').trans (p.tiny.trans p.one)

theorem shell_cost (p : Zone x z) (hd : 0 < δ) (hH : 1 ≤ H)
    (hc : 0 < C) (hk : kinetic ψ ≤ C^2*(x^10/z^2)*𝑉) :
    √𝑑*cost ψ 𝑡 ≤ C*√δ*x^4*𝑉 := by
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  have ht := depth_pos p hH
  have hh := zero_lt_one.trans_le hH
  rw [cost,←sqrt_mul (width_pos p hd).le,sqrt_le_iff]
  refine ⟨by positivity,(mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk hv.le) ht.le)
    (width_pos p hd).le).trans ?_⟩
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt hd.le,angular,depth]
  field_simp
  exact hH

theorem escape_price (p : Zone x z) (hH : 1 ≤ H) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hc : 0 < C) (hn : (N:ℝ) ≤ 2*x^4*𝑉) (hk : kinetic ψ ≤ C^2*(x^10/z^2)*𝑉) :
    escape ψ N 𝑑 𝑡 ≤ (fixedPart δ C H + restPart δ C H/z)*x^4*𝑉 := by
  have hz := p.zpos
  have he : 𝑑*𝑡 = δ*H*x^4 := by rw [angular,depth];field_simp
  rw [escape,arcCost,fixedPart,restPart]
  simp only [div_eq_mul_inv]
  have h₁ := face_price p hH hd hd' hc hn hk
  have h₂ := angular_cost p hd hd' hc hk
  have h₃ := shell_cost p hd hH hc hk
  have h₄ := radial p hH hk
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄,congrArg (· * 𝑉) he]

end Crest
end Moat
