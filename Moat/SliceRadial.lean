module

public import Moat.SliceHead

/-! # Occupation from a lower frequency cutoff and an exact change of variables
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Slice
open FourLeg
variable {L : ℕ} [NeZero L] {Q P k l p q x y z u : Site L}
    {t a b c d ε C H r w h : ℝ} {T U : Duet.Kernel L} {f g : Site L → ℝ}
    {A B F G W : Array4 L ℝ} {s : Finset (Site L)}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
theorem total_le (hh : 0 < h)
    (hs : ∀ k l p q, k+l+p+q = Q → A k l p q ≠ 0 → h ≤ f k) :
    total Q A ≤ radial Q f A / h^2 := by
  have hv := volume_pos L
  rw [le_div_iff₀ (by positivity),total_eq,radial,cost,mul_assoc,mul_comm _ (h^2),←scan_mul Q]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply scan_le
  intro k l p q ht
  simp only [axis,sqr]
  by_cases he : A k l p q = 0
  · simp [he]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le (hs k l p q ht he) 2)
    (sq_nonneg _)

theorem radial_eq (Q : Site L) (f : Site L → ℝ) (A : Array4 L ℝ) :
    radial Q f A = 𝑽^3*(∑ q, ∑ p, ∑ k, f k^2 * A k (rest Q k p q) p q ^ 2) := by
  rw [radial,cost,←scan_ab];rfl

theorem radial_back (Q : Site L) (f : Site L → ℝ) (A : Array4 L ℝ) :
    radial Q f A = 𝑽^3*(∑ p, ∑ k, ∑ q, f k^2 * A k (rest Q q k p) p q ^ 2) := by
  have he (D : Array4 L ℝ) : scan Q (back D) = scan Q D := by
    simp only [back,both,ac,bd,scan_ab,scan_bc,scan_cd]
  rw [radial,cost,←he];rfl

theorem compare (hf : ∀ k l p q, k+l+p+q = Q → A k l p q ≠ 0 →
    f k^2 ≤ C * legs g k l p q) :
    radial Q f A ≤ C*debt Q g A := by
  have hv := volume_pos L
  rw [radial,cost,debt,mul_left_comm C,←scan_mul Q C]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply scan_le
  intro k l p q ht
  dsimp only [axis]
  by_cases ha : A k l p q = 0
  · simp [ha]
  exact (mul_le_mul_of_nonneg_right (hf k l p q ht ha) (sq_nonneg _)).trans_eq (by ring)

end Slice
end Moat
