module

public import Moat.TripleSquare

/-! # The finite-lattice Riesz representative of a three-body row
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace TripleSquare
open Moat.Duet
variable {L : ℕ} [NeZero L] {Q p q : Site L} {f d y z : Site L → ℝ}
    {t v u : ℝ} {U T : Kernel L}
local notation "𝑽" => volume L
def dual (Q : Site L) (d y : Site L → ℝ) (p q : Site L) :=
  legs Q y p q / (𝑽 * legs Q d p q)

def pairing (y z : Site L → ℝ) := 𝑽*∑ q, y q*z q

def dualCost (Q : Site L) (d y : Site L → ℝ) :=
  (∑ q, ∑ p, legs Q y p q^2/legs Q d p q)/6

omit [NeZero L] in
theorem compatible (hd : ∀ p, 0 ≤ d p) (hy : ∀ p, d p = 0 → y p = 0)
    (h : legs Q d p q = 0) : legs Q y p q = 0 := by
  unfold legs at *
  have h₁ := hd p
  have h₂ := hd q
  have h₃ := hd (Q-p-q)
  rw [hy p (by linarith),hy q (by linarith),hy (Q-p-q) (by linarith)]
  ring

omit [NeZero L] in
theorem dual_full (Q : Site L) (d y : Site L → ℝ) : Full Q (dual Q d y) := by
  constructor
  · intro p q
    rw [dual,dual,(full Q d).1 p q,(full Q y).1 p q]
  intro p q
  rw [dual,dual,(full Q d).2 p q,(full Q y).2 p q]

theorem dual_eq (Q : Site L) (d y : Site L → ℝ) :
    weight Q d (dual Q d y) = dualCost Q d y := by
  have h := volume_pos L
  have he (p q : Site L) : 𝑽^2*(legs Q d p q*dual Q d y p q^2) =
      legs Q y p q^2/legs Q d p q := by
    by_cases hz : legs Q d p q = 0
    · simp [hz]
    rw [dual]
    field_simp
  rw [weight,dualCost,div_mul_eq_mul_div]
  simp only [mul_sum,he]

theorem dual_pairing (hd : ∀ p, 0 ≤ d p) (hy : ∀ p, d p = 0 → y p = 0) (hu : Full Q U) :
    𝑽^2/3 * (∑ q, ∑ p, legs Q d p q*dual Q d y p q*U p q) = pairing y (marginal U) := by
  have hv := volume_pos L
  have he (p q : Site L) : legs Q d p q*dual Q d y p q*U p q =
      (1/𝑽)*(legs Q y p q*U p q) := by
    by_cases hz : legs Q d p q = 0
    · rw [compatible hd hy hz,hz];ring
    rw [dual]
    field_simp
  simp only [he,←mul_sum,contract hu,pairing]
  field_simp

end TripleSquare
end Moat
