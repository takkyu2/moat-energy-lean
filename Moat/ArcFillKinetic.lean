module

public import Moat.SliceRadial

/-! # Pointwise height bounds for the four kinetic multipliers
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace ArcFill
open FourLeg Slice Chords
variable {Z D β ρ : ℝ}
variable {L : ℕ} [NeZero L] {Q P k l p q x y z u : Site L}
    {t a b c d ε C H r w h : ℝ} {T U : Duet.Kernel L} {f g : Site L → ℝ}
    {A B F G W : Array4 L ℝ} {s : Finset (Site L)}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
omit [NeZero L] in
theorem kinetic (hu : height p ≤ C*r) : kin p ≤ C^2*r^2 := by
  have hh := pow_le_pow_left₀ (height_nonneg p) hu 2
  rw [height,sq_abs,mul_pow] at hh
  exact hh

omit [NeZero L] in
theorem four (hk : height k ≤ C*r) (hl : height l ≤ C*r) (hp : height p ≤ C*r)
    (hq : height q ≤ C*r) : legs kin k l p q ≤ 4*C^2*r^2 := by
  rw [legs]
  linarith only [kinetic hk,kinetic hl,kinetic hp,kinetic hq]

omit [NeZero L] in
theorem bend_one (p : Site L) : bend p ≤ 9*kin p := by
  rw [bend,kin,show 4 = 2+2 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right (g_sq_le_nine _) (sq_nonneg _)

theorem bend_bound (Q : Site L) (A : Array4 L ℝ) :
    debt Q bend A ≤ 9*debt Q kin A := by
  have hv := volume_pos L
  rw [debt,debt,mul_left_comm (9:ℝ),←scan_mul Q 9]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply scan_le
  intro k l p q _
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simp only [legs,mul_add]
  exact add_le_add (add_le_add (add_le_add (bend_one _) (bend_one _))
    (bend_one _)) (bend_one _)

end ArcFill
end Moat
