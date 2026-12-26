module

public import Moat.TrioNormal
public import Moat.TrioCapacity

/-! # The logarithmic pair integral also bounds the normal-term degree
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Trio
open Moat.Lens
variable {L : ℕ} [NeZero L] {I : Type} [Fintype I]
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {U : Site L → I → ℝ} {T : Site L → I → E →ₗ[ℂ] F}
    {Z : Finset (Site L)} {v : Site L → E} {ρ : Site L → ℝ} {A M D : ℝ}


open Chords
variable {s δ : ℝ}

/-- Regularized inverse two-particle kinetic cost, on the original finite torus. -/
def inverse (δ : ℝ) (P q : Site L) :=
  (δ^2 + height q ^ 2 + height (P-q) ^ 2)⁻¹

def pairSum (δ : ℝ) (P : Site L) := (∑ q, inverse δ P q) / volume L

theorem count_joint (hd : 0 < δ) (hs : δ ≤ s) (P : Site L) :
    ((joint P (5*s)).card:ℝ) ≤ 51*s^2 * (pairSum δ P * volume L) := by
  rw [pairSum,div_mul_cancel₀ _ (volume_pos L).ne',mul_sum]
  calc
    _ = ∑ _q ∈ joint P (5*s), (1:ℝ) := by simp
    _ ≤ ∑ q ∈ joint P (5*s), 51*s^2 * inverse δ P q := by
      apply sum_le_sum
      intro q hq
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hq
      rw [inverse,←div_eq_mul_inv,one_le_div (by positivity)]
      linarith only [pow_le_pow_left₀ hd.le hs 2,
        pow_le_pow_left₀ (by unfold height; positivity) h₁ 2,
        pow_le_pow_left₀ (by unfold height; positivity) h₂ 2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by
      unfold inverse
      positivity

omit [Fintype I] [InnerProductSpace ℂ E] in
theorem log_degree (hz : ∀ z ∈ Z, gap z 0 ≤ s) (hd : 0 < δ) (hs : δ ≤ s)
    (hr : ∀ k, ρ k ≠ 0 → height k ≤ s) (hv : ∀ q, v q ≠ 0 → height q ≤ s)
    (ha : 0 ≤ D) (hi : ∀ P, U P ≠ 0 → pairSum δ P ≤ D)
    (t : Site L) : degree (links Z U ρ v t) (51*s^2*(D*volume L)) := by
  have hl := volume_pos L
  exact degree_le hz (hd.le.trans hs) hr hv (by positivity) (fun P hP =>
    (count_joint hd hs P).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hi P hP) hl.le) (by positivity))) t

end Trio
end Moat
