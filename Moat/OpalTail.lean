module

public import Moat.OpalGain
public import Moat.OpalVector

/-! # Controlling high total momentum for either polarization separately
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

theorem arc_sum (z : Zone w η α B) (hm : Clouded μ η w)
    (hl : step L ≤ w/4) (hd : 0 < δ) (hd' : δ ≤ 1) (he : 10^10*η ≤ δ)
    (hP : δ*w ≤ gap P 0) (T : Skein.Input L Bool E) (o : Bool) :
    𝑉*(δ^2*‖Coral.slice T P o‖^2) ≤ (12*10^18)*w*(∑ k, toll w 𝑯 T k (P-k)) +
      10^14*𝑉*‖∑ i, Coral.slice T P i‖^2 := by
  let A := δ^2*‖Coral.slice T P o‖^2
  let B₁ := 10^14*‖∑ i, Coral.slice T P i‖^2
  let f := fun k => toll w 𝑯 T k (P-k)
  have hw := z.hw
  have hv := volume_pos L
  have hf (k) : 0 ≤ f k := toll_nonneg hw 𝑯 T k (P-k)
  have hpos : 0 ≤ ∑ k, f k := sum_nonneg fun k _ => hf _
  change 𝑉*A ≤ 12*10^18*w*(∑ k, f k) + _
  rw [mul_comm (10^14) 𝑉,mul_assoc 𝑉]
  by_cases hh : A ≤ B₁
  · exact (mul_le_mul_of_nonneg_left hh hv.le).trans (le_add_of_nonneg_left (by positivity))
  have h₀ : w ≤ 1/100 := by nlinarith only [z.hw',z.hη,z.hη']
  have h₁ : w*𝑉/40000*(A-B₁) ≤ 3*10^14*w^2*∑ k, f k := by
    refine (mul_le_mul_of_nonneg_right (size hw h₀ hl P)
      (sub_nonneg.mpr (le_of_not_ge hh))).trans ?_
    rw [←nsmul_eq_mul,←sum_const,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (band P w))
      fun k _ _ => mul_nonneg (by positivity) (hf k))
    apply sum_le_sum
    intro k hk
    obtain ⟨h₁,h₂⟩ := gain z hm hk hd hd' he hP
    obtain ⟨_,hx,_,hp,_⟩ := radii hw hk hP
    have ht := Coral.price_le hw hx (show rad w k ≤ rad w (P-k) by linarith only [hp,hd])
      𝑯 T
    rw [add_sub_cancel] at ht
    unfold f A B₁
    linarith only [ht,recover hd _ h₁ h₂ (Coral.slice T P) o]
  apply le_of_mul_le_mul_left _ hw
  change w*(𝑉*A) ≤ w*(12*10^18*w*(∑ k, f k)+𝑉*B₁)
  linarith only [h₁]

theorem tails (z : Zone w η α B) (hm : Clouded μ η w)
    (hl : step L ≤ w/4) (hd : 0 < δ) (hd' : δ ≤ 1) (he : 10^10*η ≤ δ)
    (hσ : Across.UnitMask σ) (hcore : ∀ P, gap P 0 ≤ δ*w → σ P = 1)
    (T : Skein.Input L Bool E) (o : Bool) :
    𝑉*(δ^2*Olive.tail σ (fun y => T y o)) ≤
      (12*10^18)*w*Hazel.gap w 𝑯 T +
      (10^14*𝑉)*Olive.tail σ (fun y => ∑ i, T y i) := by
  have hw := z.hw
  rw [←summed,Olive.tail,Olive.tail,mul_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro P _
  rw [together]
  have ht : 0 ≤ ∑ k, toll w 𝑯 T k (P-k) :=
    sum_nonneg fun k _ => toll_nonneg hw ..
  by_cases hP : gap P 0 ≤ δ*w
  · simp only [hcore P hP,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero]
    positivity
  have hs := hσ P
  have h₁ := mul_le_mul_of_nonneg_left (arc_sum z hm hl hd hd' he (le_of_not_ge hP) T o)
    (sq_nonneg (1-σ P))
  have h₂ := mul_le_of_le_one_left (show 0 ≤ 12*10^18*w*(∑ k, toll w 𝑯 T k (P-k))
    by positivity) (show (1-σ P)^2 ≤ 1 by nlinarith only [hs.1,hs.2])
  change 𝑉*(δ^2*((1-σ P)^2*‖Coral.slice T P o‖^2)) ≤ _
  linarith only [h₁,h₂]

end Opal
end Moat
