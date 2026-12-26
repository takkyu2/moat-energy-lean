module

public import Moat.FourLegResult

/-! # Combining the error rows of a quartet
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
theorem second_pos (T : Duet.Kernel L) : 0 ≤ Duet.second T := by
  unfold Duet.second;positivity

theorem sum_bound (T U : Duet.Kernel L) :
    Duet.second (T+U) ≤ 2*(Duet.second T + Duet.second U) := by
  simp only [Duet.second,Pi.add_apply,←mul_add,←sum_add_distrib]
  rw [mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [mul_sum]
  exact sum_le_sum fun q _ => sum_le_sum fun p _ => by
    linarith only [sq_nonneg (T p q-U p q)]

def swap (T : Duet.Kernel L) (p q : Site L) := T q p
def half (T : Duet.Kernel L) (p q : Site L) := T p q/2

theorem second_swap (T : Duet.Kernel L) : Duet.second (swap T) = Duet.second T := by
  rw [Duet.second,Duet.second,sum_comm];rfl

theorem pair_bound (T : Duet.Kernel L) : Duet.second (T+swap T) ≤ 4*Duet.second T := by
  have hh := sum_bound T (swap T)
  rw [second_swap] at hh;linarith only [hh]

theorem second_half (T : Duet.Kernel L) : Duet.second (half T) = Duet.second T/4 := by
  simp only [Duet.second,half,div_pow,←sum_div];ring

theorem second_sub (T U : Duet.Kernel L) :
    Duet.second (T-U) ≤ 2*(Duet.second T + Duet.second U) := by
  have hh := sum_bound T (-U)
  rw [show Duet.second (-U) = Duet.second U by simp [Duet.second]] at hh
  rwa [sub_eq_add_neg]

end Slice
end Moat
