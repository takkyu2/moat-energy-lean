module

public import Moat.CoralTilt

/-! # A stable comparison of signed radial responses away from zero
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

def price : ℝ := 4*π*slope

theorem price_range : 0 ≤ price ∧ price ≤ 16 := by
  have hs := slope_range
  have hn : 0 ≤ slope := by linarith only [hs.1]
  unfold price
  constructor
  · positivity
  exact (mul_le_mul (mul_le_mul_of_nonneg_left pi_lt_four.le (by norm_num)) hs.2 hn
    (by norm_num)).trans (by norm_num)

theorem small_resp (hb : 0 ≤ b) (hx : 0 < x) : |resp b x| ≤ 1/x := by
  unfold resp
  rw [abs_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) hx]
  linarith only [hb]

theorem perturb_resp (hη : 0 < η) (hη' : η ≤ 1/100)
    (ht : 1 ≤ t) (hx : |x-t| ≤ η) (hb : 0 ≤ b) (hb' : |price-b| ≤ 144*η) :
    |resp b x - resp price t| ≤ 600*η := by
  have hh := abs_le.mp hx
  have hx' : 1/2 ≤ x := by linarith
  have ht' : 0 < t := by linarith
  have h₀ := price_range.1
  have hk : |price-x*t| ≤ 2*(t^2+price) := by
    apply abs_le.mpr
    have he := mul_le_mul_of_nonneg_right (show x ≤ 2*t by linarith) ht'.le
    constructor <;> linarith only [he,h₀,sq_nonneg t,
      mul_nonneg (show 0 ≤ x by linarith) ht'.le]
  have h₁ : (1:ℝ)/4 ≤ x^2+b := by nlinarith only [hx',hb]
  have h₂ : t ≤ t^2+price := by nlinarith only [ht,h₀]
  have h₃ := mul_le_mul_of_nonneg_left hb' ht'.le
  have ha := abs_add_le ((x-t)*(price-x*t)) (t*(price-b))
  rw [abs_mul,abs_mul,abs_of_pos ht'] at ha
  have hi := ha.trans (add_le_add (mul_le_mul hx hk (abs_nonneg _) hη.le) h₃)
  have eq : resp b x - resp price t =
      ((x-t)*(price-x*t)+t*(price-b))/((x^2+b)*(t^2+price)) := by
    unfold resp
    rw [div_sub_div _ _ (show x^2+b ≠ 0 by linarith) (by positivity)]
    ring
  rw [eq,abs_div,abs_of_pos (mul_pos (by linarith : 0 < x^2+b) (by positivity)),
    div_le_iff₀ (mul_pos (by linarith : 0 < x^2+b) (by positivity))]
  refine hi.trans ?_
  linarith only [mul_le_mul_of_nonneg_left h₂ hη.le,
    mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ η*(t^2+price)),
    show 0 ≤ η*(t^2+price) by positivity]

theorem large_resp (hη : 0 < η) (hη' : η ≤ 1/100) (ht : 1 ≤ t)
    (hl : 1 ≤ η*t) (hx : |x-t| ≤ η) (hb : 0 ≤ b) :
    |resp b x - resp price t| ≤ 600*η := by
  have ht' : 0 < t := by linarith
  have hx' : t/2 ≤ x := by linarith only [(abs_le.mp hx).1,ht,hη']
  have hp : 0 < x := by linarith
  refine (abs_sub _ _).trans (add_le_add (small_resp hb hp)
    (small_resp price_range.1 ht') |>.trans ?_)
  have h₁ := (div_le_iff₀ ht').mpr hl
  have h₂ : 1/x ≤ 2*η := by
    rw [div_le_iff₀ hp]
    linarith only [hl,mul_le_mul_of_nonneg_left hx' hη.le]
  linarith only [h₁,h₂,hη]

end Coral
end Moat
