module

public import Moat.CrestScale

/-! # The two terms of the initial radial cutoff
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
theorem roots (p : Zone x z) (hc : 0 < C) (hn : (N:ℝ) ≤ 2*x^4*𝑉)
    (hk : kinetic ψ ≤ C^2*(x^10/z^2)*𝑉) :
    √N ≤ 2*x^2*√𝑉 ∧ √(kinetic ψ) ≤ C*x^5/z*√𝑉 := by
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  constructor
  · rw [sqrt_le_iff,mul_pow,mul_pow,sq_sqrt hv.le]
    exact ⟨by positivity,by linarith only [hn,show 0 ≤ x^4*𝑉 by positivity]⟩
  rw [sqrt_le_iff,mul_pow,div_pow,mul_pow,sq_sqrt hv.le]
  exact ⟨by positivity,hk.trans_eq (by ring)⟩

theorem start_price (p : Zone x z) (hH : 1 ≤ H) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hn : (N:ℝ) ≤ 2*x^4*𝑉) (hr : √N ≤ 2*x^2*√𝑉) :
    √𝑡*((𝑡/𝑑^2)*√𝑉 + √𝑑*√N/𝑑^2)*√N ≤
      (2*H^2/δ^2 + 2*H/δ^2)*𝑠 := by
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  have ht := depth_pos p hH
  have hh := zero_lt_one.trans_le hH
  rw [mul_add,add_mul,add_mul]
  apply add_le_add
  · refine (mul_le_mul (mul_le_mul_of_nonneg_right (depth_root p hH) (by positivity))
      hr (sqrt_nonneg _) (by positivity)).trans ?_
    rw [show H*x*(𝑡/𝑑^2*√𝑉)*(2*x^2*√𝑉) =
      H*x*(𝑡/𝑑^2)*(2*x^2)*𝑉 by linear_combination (H*x*(𝑡/𝑑^2)*(2*x^2)) * sq_sqrt hv.le]
    rw [depth,angular]
    field_simp
    nlinarith only [p.one]
  rw [show √𝑡*(√𝑑*√N/𝑑^2)*√N = √𝑡*√𝑑*N/𝑑^2 by
    linear_combination (√𝑡*√𝑑/𝑑^2)*sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul (area_root p hH hd hd') hn (by positivity) (by positivity)) (sq_nonneg _)).trans ?_
  rw [angular]
  field_simp
  linarith only [p.one]

end Crest
end Moat
