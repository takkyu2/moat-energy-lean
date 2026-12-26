module

public import Moat.SplitLegPart
public import Moat.SplitLegCount

/-! # The precise mass budget for scattering one far leg
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace SplitLeg
open Contour Chords Bristle
open Offset hiding value
variable {L : ℕ} [NeZero L] {Q i j p q k l : Site L} {H a w t r ρ : ℝ}
    {T U : Duet.Kernel L} {f : Site L → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
local notation "𝕄" => TripleSquare.weight Q (Tiles.mass w)
set_option exponentiation.threshold 5000
theorem equal_far (ht : Duet.Full Q T) (f : Site L → ℝ) :
    (∑ q, ∑ p, f q * first a T p q^2) = ∑ q, ∑ p, f (Q-p-q) * first a T p q^2 := by
  refine Eq.trans (flip_sum Q (fun p q => f q * first a T p q^2)).symm ?_
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by rw [←fixed ht p q]

theorem price (ht : Duet.Full Q T) (hu : unique Q a T) (hf : ∀ p, 0 ≤ f p) :
    𝑽^2*(∑ q, ∑ p, f (Q-p-q)*first a T p q^2) ≤ TripleSquare.weight Q f T := by
  rw [TripleSquare.weight,count ht hu (TripleSquare.full Q f)]
  simp only [TripleSquare.legs,add_mul,sum_add_distrib]
  rw [equal_far (a:=a) ht f]
  have hh : 0 ≤ ∑ q, ∑ p, f p*first a T p q^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun p _ => mul_nonneg (hf p) (sq_nonneg _)
  linarith only [mul_nonneg (sq_nonneg 𝑽) hh]

theorem budget (hL : 4 ∣ L) (ha : 0 < a) (hh : 0 < H) (hg : H ≤ (a/2)^2)
    (hr : 2*(10^46*(H/(a/2))) ≤ ρ) (hs : ρ < a/2)
    (ht : Pollen.active 𝑺 a T) (hf : Duet.Full 𝑺 T) (w : ℝ) :
    let U := first a (cut 𝑺 H T)
    placed 𝑺 a H ρ U ∧
    𝑽^2*(∑ q, ∑ p, Tiles.mass w (𝑺-p-q)*U p q^2) ≤
      TripleSquare.weight 𝑺 (Tiles.mass w) T ∧
    3*Duet.second U ≤ Duet.second T := by
  obtain ⟨hu,hp⟩ := project hL ha hh hg hr hs ht
  refine ⟨hp,(price (full hf) hu (Plume.positive w)).trans (mass ..),?_⟩
  rw [←first_norm (full hf) hu]
  exact size ..

end SplitLeg
end Moat
