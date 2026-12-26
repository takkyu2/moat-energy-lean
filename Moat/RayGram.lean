module

public import Moat.Ray
public import Moat.FourierCommutator

/-! # A contraction for the sharp commutator
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ray
open Moat.Spectral Moat.Dual Moat.Mirror
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {r a b c d t s : ℝ} {ψ : Wave (Site L)} {f g h p q : Site L → ℝ}
    {T U : Mirror.Test I L}


theorem square_packet (f : Site L → ℝ) (x y : Site L) :
    overlap (packet f x) (packet f y) = packet (fun q => f q ^ 2) x y := by
  have he := Localized.overlap_frequencies (fun _ : Unit => f) x y () ()
  rw [Localized.frequencies,copy,copy,Color.flat_same,Fintype.card_bool,Nat.cast_ofNat] at he
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  refine he.trans ?_
  rw [packet,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [Localized.outer,Complex.ofReal_pow]; ring

def gramPart (r : ℝ) (f : Site L → ℝ) (v : Site L → Wave (Space I (Site L))) :=
  ∑ x, ∑ y, (overlap (freeMode I r (packet f x)) (freeMode I r (packet f y)) *
    ⟪v x,v y⟫_ℂ).re

omit [Nonempty I] in
theorem gram_eq (hr : 1 < r) (f : Site L → ℝ) (v : Site L → Wave (Space I (Site L))) :
    gramPart r f v = r * ∑ q, (f q)^2 * ‖fourier v q‖^2 := by
  rw [← Localized.energy_packet (fun q => (f q)^2)]
  simp only [gramPart,free_gram I hr,square_packet,Localized.energyForm,
    mul_assoc,Complex.re_ofReal_mul,mul_sum]

omit [Nonempty I] in
theorem gram_le (hr : 1 < r) (hf : ∀ q, |f q| ≤ 1)
    (v : Site L → Wave (Space I (Site L))) :
    gramPart r f v ≤ r * ∑ y, ‖v y‖^2 := by
  rw [gram_eq hr,← parseval v]
  apply mul_le_mul_of_nonneg_left _ (zero_lt_one.trans hr).le
  exact sum_le_sum fun q _ => mul_le_of_le_one_left (sq_nonneg _)
    (by rw [←sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hf _))

end Ray
end Moat
