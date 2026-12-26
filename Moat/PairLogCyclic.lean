module

public import Moat.PairLogGram

/-! # Summing the cyclic exchange without any loss in the leading term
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

def total (G : Site L → Site L → Site L → ℝ) := ∑ k, ∑ l, ∑ v, G k l v

def triple (F : Site L → Site L → Site L → E) (k l v : Site L) :=
  F k l v + F l v k + F v k l

theorem rotate_three (G : Site L → Site L → Site L → ℝ) :
    total (fun k l v => G l v k) = total G := by
  unfold total
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem cycles (hw : 0 < w) (σ : ℝ) (F : Site L → Site L → Site L → E) :
    total (fun k l v => ‖triple F k l v‖^2 * propagator σ k l v) ≤
      3 * total (fun k l v => ‖F k l v‖^2 * meter σ w k l v) := by
  let G := fun k l v => ‖F k l v‖^2 * meter σ w k l v
  refine le_trans (b:=total fun k l v => G k l v + G l v k + G v k l) ?_ ?_
  · exact sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun v _ =>
      cycle hw σ k l v (F k l v) (F l v k) (F v k l)
  have h₁ := rotate_three G
  have h₂ := rotate_three fun k l v => G l v k
  change _ ≤ 3*total G
  simp only [total,sum_add_distrib] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem regroup (G : Site L → Site L → Site L → ℝ) :
    total G = ∑ v, ∑ P, ∑ k, G k (P-k) v := by
  rw [←rotate_three G]
  unfold total
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm (f:=fun P k => G k (P-k) v)]
  refine sum_congr rfl fun k _ => ?_
  symm
  exact Equiv.sum_comp (Equiv.subRight k) (fun q => G k q v)

theorem column (σ w : ℝ) (P v : Site L)
    (h : ∀ k, ‖F k (P-k) v‖ ≤ ‖U P v‖) :
    ∑ k, ‖F k (P-k) v‖^2 * meter σ w k (P-k) v ≤ 𝑉 * (row σ w P v*‖U P v‖^2) := by
  rw [row,←mul_assoc,mul_div_cancel₀ _ (volume_pos L).ne',mul_comm, mul_sum]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (h k) 2) (meter_nonneg ..)

end PairLog
end Moat
