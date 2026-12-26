module

public import Moat.CrestPrice

/-! # The summed outer shells cost a vanishing fraction of the mass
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
def slopeCost (δ C H : ℝ) :=
  40000000000000000 * (2*H^2/δ^2 + 2*H/δ^2) +
  320000000000000000 * (12*C/δ + 400008*C/δ^2)

theorem slope_price (p : Zone x z) (hH : 1 ≤ H) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hc : 0 < C) (hn : √N ≤ 2*x^2*√𝑉) (hk : √(kinetic ψ) ≤ C*x^5/z*√𝑉) :
    (12/𝑑*√𝑉 + (4*√𝑑/√𝑡 + 200000/√√𝑡)*(√N/𝑑^2))*√(kinetic ψ) ≤
      (12*C/δ + 400008*C/δ^2)*𝑠 := by
  have hx := p.pos
  have hz := p.zpos
  have hv := volume_pos L
  have ht := depth_pos p hH
  rw [add_mul,add_mul (12*C/δ)]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left hk (by unfold angular; positivity)).trans ?_
    rw [show 12/𝑑*√𝑉*(C*x^5/z*√𝑉) = 12/𝑑*(C*x^5/z)*𝑉 by
      linear_combination (12/𝑑*(C*x^5/z))*sq_sqrt hv.le]
    rw [angular]
    field_simp
    linarith only [p.one]
  have hh : 4*√𝑑/√𝑡 + 200000/√√𝑡 ≤ 200004*z/x := by
    have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 200000)
      hx (fourth_root p hH)
    rw [mul_div_assoc]
    have hu : 200000/x ≤ 200000*z/x :=
      div_le_div_of_nonneg_right (by linarith only [p.one]) hx.le
    rw [mul_div_assoc] at hu
    rw [mul_div_assoc 200004]
    linarith only [ratio_root p hH hd hd',he,hu]
  refine (mul_le_mul (mul_le_mul hh (div_le_div_of_nonneg_right hn (sq_nonneg _))
    (by positivity) (by positivity)) hk (by positivity) (by positivity)).trans ?_
  rw [show 200004*z/x*(2*x^2*√𝑉/𝑑^2)*(C*x^5/z*√𝑉) =
      200004*z/x*(2*x^2/𝑑^2)*(C*x^5/z)*𝑉 by
    linear_combination (200004*z/x*(2*x^2/𝑑^2)*(C*x^5/z))*sq_sqrt hv.le]
  rw [angular]
  field_simp
  linarith only [p.one]

theorem face_price (p : Zone x z) (hH : 1 ≤ H) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hc : 0 < C) (hn : (N:ℝ) ≤ 2*x^4*𝑉) (hk : kinetic ψ ≤ C^2*(x^10/z^2)*𝑉) :
    faceCost ψ N 𝑑 𝑡 ≤ slopeCost δ C H*𝑠 := by
  obtain ⟨h₁,h₂⟩ := roots p hc hn hk
  rw [faceCost,slopeCost]
  linarith only [start_price p hH hd hd' hn h₁,slope_price p hH hd hd' hc h₁ h₂]

end Crest
end Moat
