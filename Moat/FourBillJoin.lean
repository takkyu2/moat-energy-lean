module

public import Moat.FourBillMix
public import Moat.TipSplitResult

/-! # Contact error for the recombined quartet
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
theorem rowerr {T₀ : Duet.Kernel L}
    (hp : U + Slice.swap U + TipSplit.last U = T₀)
    (hV : Duet.second (row Q (V-R) - (U + Slice.swap U)) ≤ x)
    (hJ : Duet.second (row Q J - TipSplit.last U) ≤ y) (T : Duet.Kernel L) :
    Duet.second (row Q (V+(J-R)) - T) ≤ 4*(x+y+Duet.second (T-T₀)) := by
  let A := row Q (V-R) - (U + Slice.swap U)
  let B := row Q J - TipSplit.last U
  have he : row Q (V+(J-R)) - T = (A+B) - (T-T₀) := by
    rw [show V+(J-R) = (V-R)+J by abel,row_add,←hp]
    unfold A B
    abel
  rw [he]
  refine (Slice.second_sub ..).trans ?_
  have ha : Duet.second (A+B) ≤ 2*(x+y) := (Slice.sum_bound ..).trans
    (mul_le_mul_of_nonneg_left (add_le_add hV hJ) (by norm_num))
  linarith only [ha, Slice.second_pos (T-T₀)]

def occupation (η Z H h u b n : ℝ) :=
  mix η (4*(4*b/h^2)) (4*(16/u^3*n)) (4*(ArcFill.fraction Z H h*(4*b)/h^2))

def motion (η Z C H h u b n : ℝ) :=
  mix η b (1024*u*n) (FarSplit.fee Z C H h*b)

def bending (η Z C H h D u b n : ℝ) :=
  mix η ((17*C*D)^2*b) (9*(1024*u*n)) (9*(FarSplit.fee Z C H h*b))

def defect (Z C H ρ h u b n m : ℝ) :=
  4*(ArcFill.loss Z (8*C) H ρ h*(4*b) + 655360000*H/u^3*n + m)

end FourBill
end Moat
