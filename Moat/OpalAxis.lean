module

public import Moat.OpalGain
public import Moat.HazelAxes

/-! # The axis overlap has a nonvanishing coefficient in the lost kinetic price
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
local notation "𝑯" => Stem.mean μ (Tariff.low α B w)

theorem small (z : Zone w η α B) : w ≤ 1/100 := by
  nlinarith only [z.hw',z.hη,z.hη']

theorem area_gap (z : Zone w η α B) (hm : Clouded μ η w)
    (hl : step L ≤ w/4) (hη : η ≤ 1/10^10) :
    𝑉 ≤ (4*10^10)*w*area (𝑯 false - 𝑯 true) := by
  have hw := z.hw
  have h₁ : (w*𝑉/40000)*(1/1000)^2 ≤ w^2*area (𝑯 false-𝑯 true) := by
    refine (mul_le_mul_of_nonneg_right (size hw (small z) hl (0 : Site L))
      (sq_nonneg _)).trans ?_
    rw [←nsmul_eq_mul,←sum_const,area,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (band (0 : Site L) w))
      fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    apply sum_le_sum
    intro k hk
    simpa only [mul_pow,neg_sq,Pi.sub_apply] using
      pow_le_pow_left₀ (by norm_num) (primary z hm hk hη) 2
  apply le_of_mul_le_mul_left _ hw
  linarith only [h₁]

def overlap (T : Skein.Input L Bool E) :=
  ∑ y, (⟪T y false,T y true⟫_ℂ).re

theorem mixed (z : Zone w η α B) (hm : Clouded μ η w)
    (hl : step L ≤ w/4) (hη : η ≤ 1/10^10) (ha : ∀ y, Ray.aligned (T y)) :
    𝑉*overlap T ≤ (8*10^10)*w*(∑ y, Hazel.axis 𝑯 (T y)) := by
  rw [overlap,mul_sum,mul_sum]
  apply sum_le_sum
  intro y _
  have hh := mul_le_mul_of_nonneg_right (area_gap z hm hl hη) (ha y false true)
  have ht : area (𝑯 false - 𝑯 true)/2*(⟪T y false,T y true⟫_ℂ).re ≤
      Hazel.axis 𝑯 (T y) := by
    let f := fun i j => area (𝑯 i - 𝑯 j)/2*(⟪T y i,T y j⟫_ℂ).re
    have hf (i j : Bool) : 0 ≤ f i j :=
      mul_nonneg (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)) (ha y i j)
    exact (single_le_sum (f:=f false) (fun i _ => hf false i) (mem_univ true)).trans
      (single_le_sum (f:=fun i => ∑ j, f i j) (fun i _ => sum_nonneg fun j _ => hf i j)
        (mem_univ false))
  linarith only [hh,mul_le_mul_of_nonneg_left ht z.hw.le]

end Opal
end Moat
