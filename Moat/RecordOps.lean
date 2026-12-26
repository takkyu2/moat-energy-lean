module

public import Moat.Recorded

/-! # The record, its charge after changing partners, and the exact local exchange
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Record
open Moat.Dual Moat.LocalTest

variable {X : Type} [Fintype X] {f g z : X → ℂ} {a b : ℝ}


def seed (f : X → ℂ) {a : ℝ} (ha : 0 < a) := test (fun _ : Unit => f) ha () ()
def stem (f g : X → ℂ) {a : ℝ} (ha : 0 < a) := inverse f g ha ∘ₗ seed f ha
def witness (f g : X → ℂ) {a : ℝ} (ha : 0 < a) := pop f ∘ₗ stem f g ha
def move (f g : X → ℂ) {a : ℝ} (ha : 0 < a) := (raise g ∘ₗ lower f) ∘ₗ stem f g ha

theorem singleton_row (hf : weight f ≤ a) : RowBound (fun _ : Unit => f) a := by
  intro i
  rw [Fintype.sum_unique,overlap_self,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg _)]
  exact hf

theorem seed_bound (hf : weight f ≤ a) (ha : 0 < a) (ψ : Wave X) :
    ‖seed f ha ψ‖^2 ≤ ‖ψ‖^2 := by
  simpa only [Fintype.sum_unique,seed] using test_bound (singleton_row hf) ha ψ

theorem seed_capture (hf : weight f ≤ a) (ha : 0 < a) (ψ : Wave X) :
    ‖lower f ψ‖^2 ≤
      2 * (⟪seed f ha ψ,lower f (lower f ψ)⟫_ℂ).re + 4*a*‖ψ‖^2 := by
  simpa only [Fintype.sum_unique,seed,two] using Spectral.local_count (singleton_row hf) ha ψ

theorem seed_free (ha : 0 < a) (hz : overlap z f = 0) (ψ : Wave X) :
    lower z (seed f ha ψ) = seed f ha (lower z ψ) :=
  test_comm ha (fun _ => hz) () () ψ

theorem stem_free (ha : 0 < a) (hz : overlap z f = 0) (hz' : overlap z g = 0) (ψ : Wave X) :
    lower z (stem f g ha ψ) = stem f g ha (lower z ψ) := by
  rw [stem,LinearMap.comp_apply,inverse_free ha hz hz',seed_free ha hz]
  rfl

theorem witness_free (ha : 0 < a) (hz : overlap z f = 0) (hz' : overlap z g = 0) (ψ : Wave X) :
    lower z (witness f g ha ψ) = witness f g ha (lower z ψ) := by
  simp only [witness,LinearMap.comp_apply,pop_lower hz,stem_free ha hz hz']

theorem move_free (ha : 0 < a) (hz : overlap z f = 0) (hz' : overlap z g = 0) (ψ : Wave X) :
    lower z (move f g ha ψ) = move f g ha (lower z ψ) := by
  simp only [move,LinearMap.comp_apply,lower_raise,hz',zero_smul,add_zero,lower_comm z f,
    stem_free ha hz hz']

theorem stem_charge (ho : overlap f g = 0) (ha : 0 < a) (ψ : Wave X) :
    ‖witness f g ha ψ‖^2 + ‖lower g (lower f (stem f g ha ψ))‖^2 +
      a*‖lower f (stem f g ha ψ)‖^2 ≤ ‖seed f ha ψ‖^2 := by
  have he := total_budget ho ha (inverse f g ha (seed f ha ψ))
  rw [cancel] at he
  exact he

theorem witness_bound (ho : overlap f g = 0) (hf : weight f ≤ a) (ha : 0 < a) (ψ : Wave X) :
    ‖witness f g ha ψ‖^2 ≤ ‖ψ‖^2 :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans <|
    (le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))).trans <|
      (stem_charge ho ha ψ).trans (seed_bound hf ha ψ)

theorem move_bound (ho : overlap f g = 0) (hf : weight f ≤ a) (ha : 0 < a)
    (hb : 1 ≤ b) (hg : weight g ≤ b*a) (ψ : Wave X) :
    ‖move f g ha ψ‖^2 ≤ b*‖ψ‖^2 := by
  have ht := (stem_charge ho ha ψ).trans (seed_bound hf ha ψ)
  let v := lower f (stem f g ha ψ)
  change ‖raise g v‖^2 ≤ _
  rw [raise_norm_sq]
  refine (add_le_add (le_mul_of_one_le_left (sq_nonneg _) hb)
    (mul_le_mul_of_nonneg_right hg (sq_nonneg _))).trans ?_
  rw [mul_assoc b a,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  linarith only [ht,sq_nonneg ‖witness f g ha ψ‖]

theorem exchange (f g : X → ℂ) (ha : 0 < a) (ψ : Wave X) :
    ⟪witness f g ha ψ,lower g (lower g ψ)⟫_ℂ =
      ⟪move f g ha ψ,lower g (lower f ψ)⟫_ℂ := by
  simp only [witness,move,LinearMap.comp_apply,pop_value,raise_adj,lower_comm f g]

end Record
end Moat
