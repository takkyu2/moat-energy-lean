module

public import Moat.PairLogBill
public import Moat.Truncated

/-! # A finite contact bound for the unweighted cyclic sum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace PairLog

open Moat.Atlas Moat.Chords Moat.Shear
variable {L : ℕ} [NeZero L] {k l q P : Site L}
  {r t w u a b e δ s₀ T B D A d α η : ℝ}
local notation "𝑉" => volume L


variable {v m n : Site L} {σ b₀ : ℝ}

variable {E : Type*} [NormedAddCommGroup E] {U : Site L → Site L → E}
    {F : Site L → Site L → Site L → E}

variable [InnerProductSpace ℂ E]

omit [NeZero L] [InnerProductSpace ℂ E] in
theorem triangle_three (x y z : E) :
    ‖x+y+z‖^2 ≤ 3*(‖x‖^2+‖y‖^2+‖z‖^2) := by
  have he := (norm_add_le (x+y) z).trans
    (add_le_add (norm_add_le x y) (le_refl ‖z‖))
  refine (pow_le_pow_left₀ (by positivity) he 2).trans ?_
  linarith only [sq_nonneg (‖x‖-‖y‖),sq_nonneg (‖x‖-‖z‖),sq_nonneg (‖z‖-‖y‖)]

omit [InnerProductSpace ℂ E] in
theorem raw_three (F : Site L → Site L → Site L → E) :
    total (fun k l v => ‖triple F k l v‖^2) ≤
      9 * total (fun k l v => ‖F k l v‖^2) := by
  let G := fun k l v => ‖F k l v‖^2
  have hh : total (fun k l v => ‖triple F k l v‖^2) ≤
      3*total (fun k l v => G k l v + G l v k + G v k l) := by
    simp only [total,mul_sum]
    exact sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun v _ =>
      triangle_three (F k l v) (F l v k) (F v k l)
  have h₁ := rotate_three G
  have h₂ := rotate_three fun k l v => G l v k
  refine hh.trans_eq ?_
  simp only [total,G,sum_add_distrib] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

omit [InnerProductSpace ℂ E] in
theorem raw_cost (h : ∀ k l v, ‖F k l v‖ ≤ ‖U (k+l) v‖) :
    total (fun k l v => ‖triple F k l v‖^2) ≤ 9*𝑉 * ∑ v, ∑ P, ‖U P v‖^2 := by
  refine (raw_three F).trans ?_
  rw [regroup,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simp only [mul_sum]
  refine sum_le_sum fun v _ => sum_le_sum fun P _ => ?_
  have he (k : Site L) : ‖F k (P-k) v‖ ≤ ‖U P v‖ := by
    simpa only [add_sub_cancel] using h k (P-k) v
  simpa only [sum_const,nsmul_eq_mul,card_univ,card_site,Nat.cast_pow,volume] using
    sum_le_sum (s:=univ) fun k _ => pow_le_pow_left₀ (norm_nonneg _) (he k) 2

end PairLog
end Moat
