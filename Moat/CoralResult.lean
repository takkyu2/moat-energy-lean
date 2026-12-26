module

public import Moat.CoralBucket
public import Moat.CoralMass

/-! # Small total-momentum tails from saturation of the physical pair projection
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


open Moat.Fiber Moat.Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : Skein.Input L Bool E} {μ σ : Site L → ℝ} {H : Bool → Site L → ℝ}

theorem result (z : Zone w η α B) (hm : Clouded μ η w)
    (hl : step L ≤ w/4) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hσ : Across.UnitMask σ) (hcore : ∀ P, gap P 0 ≤ δ*w → σ P = 1)
    (ha : ∀ y, Ray.aligned (T y)) :
    η*𝑉*(δ^2*Olive.tail σ (fun y => ∑ i, T y i)) ≤
    (1200*10^9)*w*Hazel.gap w (Stem.mean μ (Tariff.low α B w)) T +
      η*𝑉*(10^16*η^2*(∑ y, ‖∑ i, T y i‖^2)) := by
  let H := Stem.mean μ (Tariff.low α B w)
  have hw := z.hw
  have hη := z.hη
  have hv := volume_pos L
  have hw' : w ≤ η := by nlinarith only [z.hw',z.hη',hη]
  have hh (P : Site L) :
      η*𝑉*(δ^2*((1-σ P)^2*‖fourier (fun y => ∑ i, T y i) P‖^2)) ≤
      (1200*10^9)*w*(∑ k, toll w H T k (P-k)) + η*𝑉*(10^16*η^2*(∑ i, ‖slice T P i‖^2)) := by
    have hf (k : Site L) := toll_nonneg hw H T k (P-k)
    by_cases hP : gap P 0 ≤ δ*w
    · have ht : 0 ≤ ∑ k, toll w H T k (P-k) := sum_nonneg fun k _ => hf k
      rw [hcore P hP,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,mul_zero]
      positivity
    rw [together T]
    refine le_trans ?_ (bucket hw hw' z.hη' hl P hf fun k hk =>
      point z hm hk (le_of_not_ge hP) hd hd' T)
    have hs := hσ P
    have he : (1-σ P)^2 ≤ 1 := by nlinarith only [hs.1,hs.2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (sq_nonneg _) he) (sq_nonneg _)) (by positivity)
  have hsum := sum_le_sum (s:=univ) fun P _ => hh P
  simp only [sum_add_distrib,←mul_sum,summed] at hsum
  refine hsum.trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mass ha) (by positivity)) (by positivity))

end Coral
end Moat
