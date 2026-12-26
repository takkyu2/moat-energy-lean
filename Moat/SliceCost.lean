module

public import Moat.FourLegResult

/-! # Measuring a four-leg amplitude with a pointwise multiplier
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
def cost (Q : Site L) (W A : Array4 L ℝ) :=
  𝑽^3 * scan Q (fun k l p q => W k l p q ^ 2 * A k l p q ^ 2)
def unit (L : ℕ) : Array4 L ℝ := fun _ _ _ _ => 1
def total (Q : Site L) (A : Array4 L ℝ) := cost Q (unit L) A

theorem cost_nonneg (Q : Site L) (W A : Array4 L ℝ) : 0 ≤ cost Q W A := by
  have hv := volume_pos L
  simp only [cost,scan]
  positivity

theorem total_eq (Q : Site L) (A : Array4 L ℝ) :
    total Q A = 𝑽^3*scan Q (sqr A) := by
  unfold total cost unit sqr
  simp only [one_pow,one_mul]

theorem cost_ab (Q : Site L) (W A : Array4 L ℝ) : cost Q (ab W) (ab A) = cost Q W A := by
  exact congrArg ((𝑽^3) * ·) (scan_ab Q (fun k l p q => W k l p q^2*A k l p q^2))

theorem cost_bc (Q : Site L) (W A : Array4 L ℝ) : cost Q (bc W) (bc A) = cost Q W A := by
  exact congrArg ((𝑽^3) * ·) (scan_bc Q (fun k l p q => W k l p q^2*A k l p q^2))

theorem cost_cd (Q : Site L) (W A : Array4 L ℝ) : cost Q (cd W) (cd A) = cost Q W A := by
  exact congrArg ((𝑽^3) * ·) (scan_cd Q (fun k l p q => W k l p q^2*A k l p q^2))

theorem total_ab (Q : Site L) (A : Array4 L ℝ) : total Q (ab A) = total Q A := cost_ab Q (unit _) A
theorem total_bc (Q : Site L) (A : Array4 L ℝ) : total Q (bc A) = total Q A := cost_bc Q (unit _) A
theorem total_cd (Q : Site L) (A : Array4 L ℝ) : total Q (cd A) = total Q A := cost_cd Q (unit _) A

theorem flat (Q : Site L) (A : Array4 L ℝ) :
    debt Q (FourLeg.flat L) A = 4 * total Q A := by
  rw [total_eq,debt]
  simp only [legs,FourLeg.flat,scan,sqr,←mul_sum]
  ring

theorem bound (hf : ∀ k l p q, k+l+p+q = Q → A k l p q ≠ 0 →
    legs f k l p q ≤ C * W k l p q^2) :
    debt Q f A ≤ C*cost Q W A := by
  have hv := volume_pos L
  rw [debt,cost,mul_left_comm C,←scan_mul Q C]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply scan_le
  intro k l p q ht
  by_cases ha : A k l p q = 0
  · simp [ha]
  exact (mul_le_mul_of_nonneg_right (hf k l p q ht ha) (sq_nonneg _)).trans_eq (by ring)

end Slice
end Moat
