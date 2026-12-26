module

public import Moat.SplitLegCut

/-! # Kinetic control of the discarded high-frequency rows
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
omit [NeZero L] in
theorem high (hh : 0 < H) (hl : ¬low Q H p q) :
    H^2 ≤ TripleSquare.legs Q (fun j => Duet.band j^2) p q := by
  have hg (k : Site L) (hk : H < height k) : H^2 ≤ Duet.band k^2 := by
    have he := pow_le_pow_left₀ hh.le hk.le 2
    rw [height,sq_abs] at he
    exact he
  have he : H < height p ∨ H < height q ∨ H < height (Q-p-q) := by
    by_contra! hn
    exact hl hn
  simp only [TripleSquare.legs]
  rcases he with hi|hi|hi <;> linarith only [hg _ hi,sq_nonneg (Duet.band p),
    sq_nonneg (Duet.band q),sq_nonneg (Duet.band (Q-p-q))]

theorem tail (hh : 0 < H) (ht : Duet.Full Q T) :
    H^2*Duet.second (T-cut Q H T) ≤ 6*Duet.expense Q f T := by
  have hh' (q p : Site L) : H^2*(T-cut Q H T) p q ^ 2 ≤
      TripleSquare.legs Q (fun j => Duet.band j^2) p q * T p q^2 := by
    by_cases hl : low Q H p q
    · simp only [Pi.sub_apply,cut,ite_eq_left hl,sub_self,zero_pow (by decide : 2 ≠ 0),
        mul_zero,TripleSquare.legs]
      positivity
    simp only [Pi.sub_apply,cut,ite_eq_right hl,sub_zero]
    exact mul_le_mul_of_nonneg_right (high hh hl) (sq_nonneg _)
  have hu := mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun q _ =>
    sum_le_sum (s:=univ) fun p _ => hh' q p) (sq_nonneg 𝑽)
  simp only [←mul_sum] at hu
  rw [Duet.expense,Duet.level,←TripleSquare.kinetic_eq ht,TripleSquare.weight,Duet.second]
  linarith only [hu,TripleSquare.first_ge (Duet.push f)]

end SplitLeg
end Moat
