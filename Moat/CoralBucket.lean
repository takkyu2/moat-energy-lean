module

public import Moat.CoralPoint

/-! # Counting every testing arc without losing the factor of its width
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


theorem bucket {f : Site L → ℝ} (hw : 0 < w) (hw' : w ≤ η) (hη : η ≤ 1/100)
    (hl : step L ≤ w/4) (P : Site L)
    (hf : ∀ k, 0 ≤ f k) (hp : ∀ k ∈ arc P η w, a ≤ (3*10^9)*w^2*f k + b) :
    η*𝑉*a ≤ (1200*10^9)*w*(∑ k, f k) + η*𝑉*b := by
  have hv := volume_pos L
  have hz : 0 < η := hw.trans_le hw'
  have ht : 0 ≤ ∑ k, f k := sum_nonneg fun k _ => hf k
  by_cases h : a ≤ b
  · exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ η*𝑉)).trans
      (le_add_of_nonneg_left (by positivity))
  have he : (η*w*𝑉/400)*(a-b) ≤ (3*10^9)*w^2*(∑ k, f k) := by
    refine (mul_le_mul_of_nonneg_right (count hw hw' hη hl P)
      (sub_nonneg.mpr (le_of_not_ge h))).trans ?_
    rw [←nsmul_eq_mul,←sum_const,mul_sum]
    apply le_trans (b:=∑ k ∈ arc P η w, (3*10^9)*w^2*f k)
    · exact sum_le_sum fun k hk => sub_le_iff_le_add.mpr (hp k hk)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ =>
      mul_nonneg (by positivity) (hf k)
  apply le_of_mul_le_mul_left _ hw
  linarith only [he]

end Coral
end Moat
