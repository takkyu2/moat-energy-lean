module

public import Moat.CoralResult

/-! # Moving the price in the signed smoothed symbol
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Opal
open Moat.Chords Moat.Shear Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k p P q : Site L}
    {w t r η θ α B a b x y u v d δ : ℝ}
local notation "𝑉" => volume L
local notation "𝒔" => Chords.s (L:=L)
local notation "𝒄" => Chords.c (L:=L)
local notation "𝒈" => Tariff.band (L:=L)


open Moat.Coral Moat.Fiber Moat.Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : Skein.Input L Bool E} {μ σ : Site L → ℝ} {H : Bool → Site L → ℝ}

theorem compare (hd : 0 ≤ d) (hb : 0 ≤ b)
    (ht : 1 ≤ t) (hx : 1/2 ≤ x) :
    |resp b x - resp d t| ≤ 8*|x-t| + 4*|d-b| := by
  have hx' : 0 < x := by linarith
  have ht' : 0 < t := by linarith
  have he : resp b x - resp d t =
      (x-t)*(b-x*t)/((x^2+b)*(t^2+b)) + t*(d-b)/((t^2+b)*(t^2+d)) := by
    unfold resp
    field_simp
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_div,abs_mul (x-t),abs_mul t,abs_of_pos ht',
    abs_of_pos (by positivity : 0 < (x^2+b)*(t^2+b)),
    abs_of_pos (by positivity : 0 < (t^2+b)*(t^2+d))]
  apply add_le_add
  · rw [div_le_iff₀ (by positivity),mul_comm 8,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h₁ : x*t ≤ 2*x^2*t^2 := by
      have h₀ : 1/2 ≤ x*t := by nlinarith only [ht,hx]
      nlinarith only [h₀,sq_nonneg (x*t-1/2)]
    apply abs_le.mpr
    constructor <;> linarith only [h₁,mul_nonneg hx'.le ht'.le,hb,
      mul_nonneg (sq_nonneg x) hb,mul_nonneg hb (sq_nonneg t),sq_nonneg b,
      mul_nonneg (sq_nonneg x) (sq_nonneg t),mul_le_mul_of_nonneg_left
        (show 1 ≤ t^2 by nlinarith only [ht]) hb]
  rw [div_le_iff₀ (by positivity),mul_comm 4,mul_assoc,mul_comm t]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h₁ : t ≤ t^2+b := by nlinarith only [ht,hb]
  exact (le_mul_of_one_le_right ht'.le (show 1 ≤ t^2+d by nlinarith only [ht,hd])).trans
    (by linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ t^2+d),show 0 ≤ (t^2+b)*(t^2+d) by positivity])

theorem crude (hd : 0 ≤ d) (hb : 0 ≤ b) (ht : 1 ≤ t)
    (he : |x-t| ≤ η) (hη : η ≤ 1/100) (ht' : 1 ≤ η*t) :
    |resp b x - resp d t| ≤ 3*η := by
  have h₁ : 0 < t := by linarith
  have h₂ : t/2 ≤ x := by linarith only [hη,ht,(abs_le.mp he).1]
  have h₃ : 0 < x := by linarith
  have h₀ : 0 ≤ η := (abs_nonneg _).trans he
  refine (abs_sub _ _).trans ((add_le_add (small_resp hb h₃) (small_resp hd h₁)).trans ?_)
  have hh : 1/x ≤ 2*η := (div_le_iff₀ h₃).mpr (by linarith only [ht',mul_le_mul_of_nonneg_left h₂ h₀])
  linarith only [hh,(div_le_iff₀ h₁).mpr ht']

end Opal
end Moat
