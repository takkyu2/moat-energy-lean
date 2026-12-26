module

public import Moat.WeaveBounds

/-! # Normalizing a discrete approximate inverse for the low leg
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Weave
open Moat.Duet
variable {B : ℕ} [NeZero B] {Q p q r : Site B} {a b c d t n : ℝ}
    {f : Site B → ℝ} {A C P : Kernel B}

def scaled (t : ℝ) (v : Site B → ℝ) (p : Site B) := t^2 * v p / (∑ i, v i)

theorem scaled_sum (t : ℝ) {v : Site B → ℝ} (h : 0 < ∑ i, v i) :
    ∑ p, scaled t v p = t^2 := by
  rw [show scaled t v = fun p => t^2 * v p / (∑ i, v i) from rfl,←sum_div,←mul_sum,
    mul_div_cancel_right₀ _ h.ne']

theorem scaled_pos (t : ℝ) {v : Site B → ℝ} (h : ∀ p, 0 ≤ v p) (p : Site B) :
    0 ≤ scaled t v p := div_nonneg (mul_nonneg (sq_nonneg _) (h _)) (sum_nonneg fun i _ => h i)

theorem scaled_sym (t : ℝ) {v : Site B → ℝ} (h : ∀ p, v (-p) = v p) (p : Site B) :
    scaled t v (-p) = scaled t v p := by rw [scaled,scaled,h]

theorem scaled_support {v : Site B → ℝ} (h : scaled t v p ≠ 0) : v p ≠ 0 :=
  fun he => h (by simp [scaled,he])

theorem scaled_estimate {v w : Site B → ℝ} (h : ∀ p, 0 ≤ v p)
    (hw : ∀ p, v p ≠ 0 → w p * v p ≤ c) (ht : 0 ≤ c) (hc : 0 < d)
    (hs : volume B * d ≤ ∑ p, v p) (t : ℝ) :
    volume B * ∑ p, w p * (scaled t v p)^2 ≤ t^4 * c / d := by
  have hv := lt_of_lt_of_le (mul_pos (volume_pos B) hc) hs
  have he (p) : w p * (scaled t v p)^2 ≤ t^2 * c / (∑ i, v i) * scaled t v p := by
    by_cases hp : v p = 0
    · simp [scaled,hp]
    rw [sq,←mul_assoc (w p)]
    apply mul_le_mul_of_nonneg_right _ (scaled_pos t h p)
    rw [scaled,←mul_div_assoc, mul_left_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hw p hp) (sq_nonneg _)) hv.le
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => he p) (volume_pos B).le).trans ?_
  rw [←mul_sum,scaled_sum t hv]
  refine le_trans (b := volume B * (t^2*c/(volume B*d)*t^2))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
      (by positivity) (mul_pos (volume_pos B) hc) hs) (sq_nonneg _)) (volume_pos B).le) ?_
  have := volume_pos B
  field_simp
  exact le_of_eq (by ring)

theorem scaled_first {v : Site B → ℝ} (h : ∀ p, 0 ≤ v p)
    (hw : ∀ p, v p ≤ c) (ht : 0 ≤ c) (hc : 0 < d)
    (hs : volume B * d ≤ ∑ p, v p) (t : ℝ) :
    Duet.first (scaled t v) ≤ t^4 * c / d := by
  simpa only [one_mul,Duet.first] using scaled_estimate (w := fun _ => 1) h
    (fun p _ => (one_mul _).le.trans (hw p)) ht hc hs t

theorem scaled_column {v : Site B → ℝ} (h : ∀ i, (∑ j, v (i,j)) ≤ a * (volume B * d))
    (ha : 0 ≤ a) (hc : 0 < d) (hs : volume B * d ≤ ∑ p, v p) (t : ℝ) (i : ZMod B) :
    (∑ j, scaled t v (i,j)) ≤ a*t^2 := by
  simp only [scaled,←sum_div,←mul_sum]
  rw [div_le_iff₀ (lt_of_lt_of_le (mul_pos (volume_pos B) hc) hs)]
  refine (mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)).trans ?_
  rw [mul_left_comm,←mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

end Weave
end Moat
