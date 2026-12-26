module

public import Moat.FarSplitResult

/-! # A common estimate for the two secondary amplitudes
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace FourBill
open FourLeg Graft SplitLeg
variable {L : ℕ} [NeZero L] {Q k l p q : Site L} {e : Bool}
    {t a b Y w h H D K C ε η r ρ β Z u x y z : ℝ} {T U : Duet.Kernel L}
    {V R J : Array4 L ℝ} {f : Site L → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
def mix (η x y z : ℝ) := (1+η)*x + 96*(1+1/η)*(y+z)

theorem debt_sub (hf : ∀ k, 0 ≤ f k) (Q : Site L) (J R : Array4 L ℝ) :
    debt Q f (J-R) ≤ 2*(debt Q f J+debt Q f R) := by
  have hv := volume_pos L
  simp only [debt,←mul_add]
  rw [mul_left_comm (2:ℝ),←scan_add,←scan_mul Q 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply scan_le
  intro k l p q _
  simp only [Pi.sub_apply,Pi.add_apply,←mul_add]
  rw [mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (add_nonneg
    (add_nonneg (add_nonneg (hf _) (hf _)) (hf _)) (hf _))
  linarith only [sq_nonneg (J k l p q + R k l p q)]

theorem mix_bound (he : 0 < η) (hf : ∀ k, 0 ≤ f k)
    (hV : debt Q f V ≤ x) (hJ : debt Q f J ≤ y) (hR : debt Q f R ≤ z) :
    FourLeg.quote Q η f V (J-R) ≤ mix η x y z := by
  have hh := (debt_sub hf Q J R).trans
    (mul_le_mul_of_nonneg_left (add_le_add hJ hR) (by norm_num))
  unfold FourLeg.quote
  refine (add_le_add (mul_le_mul_of_nonneg_left hV (by positivity))
    (mul_le_mul_of_nonneg_left hh (by positivity))).trans_eq ?_
  unfold mix;ring

theorem flat_bound (he : 0 < η)
    (hV : Slice.total Q V ≤ x) (hJ : Slice.total Q J ≤ y) (hR : Slice.total Q R ≤ z) :
    FourLeg.quote Q η (flat L) V (J-R) ≤ mix η (4*x) (4*y) (4*z) := by
  apply mix_bound he flat_pos <;> rw [Slice.flat]
  · exact mul_le_mul_of_nonneg_left hV (by norm_num)
  · exact mul_le_mul_of_nonneg_left hJ (by norm_num)
  exact mul_le_mul_of_nonneg_left hR (by norm_num)

end FourBill
end Moat
