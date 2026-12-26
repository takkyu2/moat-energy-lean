module

public import Moat.CoralResponse

/-! # Two separated radii detect the sum of the two orientations
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Coral
open Moat.Chords Moat.Shear Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k p P q : Site L}
    {w t r η θ α B a b x y u v d δ : ℝ}
local notation "𝑉" => volume L
local notation "𝒔" => Chords.s (L:=L)
local notation "𝒄" => Chords.c (L:=L)
local notation "𝒈" => Tariff.band (L:=L)


open Moat.Fiber

def spread (x t : ℝ) := resp price x - (x/t)*resp price t

theorem spread_le (hx : 1 ≤ x) (hx' : x ≤ 2) (ht : x+δ/4 ≤ t)
    (hd : 0 < δ) (hd' : δ ≤ 1) : δ/20000 ≤ spread x t := by
  have hx₀ : 0 < x := by linarith
  have ht₀ : 0 < t := by linarith
  have h₀ := price_range.1
  have h₁ := price_range.2
  have h₂ : δ*t^2/32 ≤ t^2-x^2 := by
    by_cases h : t ≤ 4
    · have hh : t^2 ≤ 16 := by nlinarith only [ht₀,h]
      linarith only [mul_le_mul_of_nonneg_left hh hd.le,
        mul_le_mul_of_nonneg_right (show δ/4 ≤ t-x by linarith) (by positivity : 0 ≤ t+x),
        mul_le_mul_of_nonneg_left (show 2 ≤ t+x by linarith) hd.le]
    nlinarith only [not_le.mp h,hx,hx',mul_le_mul_of_nonneg_right hd' (sq_nonneg t)]
  have h₃ : x^2+price ≤ 20 := by nlinarith only [hx,hx',h₁]
  have h₄ : t^2+price ≤ 17*t^2 := by nlinarith only [show 1 ≤ t by linarith,h₁]
  have he : spread x t = x*(t^2-x^2)/((x^2+price)*(t^2+price)) := by
    unfold spread resp
    field_simp
    ring
  rw [he,le_div_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul h₃ h₄ (by positivity) (by norm_num)) hd.le
  linarith only [hh,h₂,show 0 ≤ δ*t^2 by positivity,
    mul_le_mul_of_nonneg_right hx (show 0 ≤ t^2-x^2 from (by positivity : 0 ≤ δ*t^2/32).trans h₂)]

theorem approximation (hx : 1 ≤ x) (ht : x ≤ t)
    (ha : |a-resp price x| ≤ 600*η) (hb : |b-resp price t| ≤ 600*η) :
    |(a - x/t*b) - spread x t| ≤ 1200*η := by
  have ht₀ : 0 < t := by linarith
  have hx₀ : 0 ≤ x := by linarith
  rw [show (a - x/t*b) - spread x t =
    (a-resp price x)-x/t*(b-resp price t) by unfold spread; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (div_nonneg hx₀ ht₀.le)]
  linarith only [ha,hb,mul_le_of_le_one_left (abs_nonneg (b-resp price t))
    ((div_le_one ht₀).mpr ht)]

end Coral
end Moat
