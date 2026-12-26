module

public import Moat.OpalTilt

/-! # Strict decrease of the contrast between the two prices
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

def contrast (a b x : ℝ) := resp a x - resp b x

theorem contrast_eq (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) :
    contrast a b x = x*(b-a)/((x^2+a)*(x^2+b)) := by
  unfold contrast resp
  field_simp
  ring

theorem contrast_pos (ha : 0 ≤ a) (hb : b ≤ 16) (hab : 1 ≤ b-a)
    (hx : 1 ≤ x) (hx' : x ≤ 2) : 1/400 ≤ contrast a b x := by
  have h₀ : 0 ≤ b := by linarith
  have h₁ : 0 < x := by linarith
  have h₂ : x^2+b ≤ 20 := by nlinarith only [hx,hx',hb]
  have h₃ : x^2+a ≤ 20 := by linarith only [h₂,hab]
  rw [contrast_eq ha h₀ h₁,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul h₃ h₂ (by positivity) (by norm_num),
    mul_le_mul hx hab (by norm_num) h₁.le]

theorem contrast_drop (ha : 0 ≤ a) (hb : b ≤ 16) (hab : 1 ≤ b-a)
    (hx : 1 ≤ x) (hx' : x ≤ 2) (ht : x+δ/4 ≤ t)
    (hd : 0 < δ) (hd' : δ ≤ 1) :
    δ/400000 ≤ contrast a b x - x/t*contrast a b t := by
  have h₀ : 0 ≤ b := by linarith
  have hs : 0 < b-a := by linarith
  have h₁ : 0 < x := by linarith
  have h₂ : 0 < t := by linarith
  have hp : t^2-x^2 ≥ δ/2 := by
    linarith only [mul_le_mul_of_nonneg_right (show δ/4 ≤ t-x by linarith)
      (by positivity : 0 ≤ t+x),mul_le_mul_of_nonneg_left (show 2 ≤ t+x by linarith) hd.le]
  have h₃ : x^2+a ≤ (1-δ/1000)*(t^2+a) := by
    have he : δ*(x^2+a) ≤ δ*20 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hx,hx',hb,hab]) hd.le
    linarith only [he,hp,hd,mul_le_mul_of_nonneg_right hd' (show 0 ≤ t^2-x^2 by linarith)]
  have h₄ : x/t*contrast a b t ≤ (1-δ/1000)*contrast a b x := by
    rw [contrast_eq ha h₀ h₂,contrast_eq ha h₀ h₁]
    have h₅ : 0 < 1-δ/1000 := by linarith
    have h₆ := mul_le_mul h₃ (show x^2+b ≤ t^2+b by linarith only [hp,hd])
      (by positivity) (by positivity)
    field_simp
    nlinarith only [h₆]
  linarith only [h₄,mul_le_mul_of_nonneg_left (contrast_pos ha hb hab hx hx') hd.le]

end Opal
end Moat
