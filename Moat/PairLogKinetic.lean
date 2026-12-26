module

public import Moat.PairLogSignal

/-! # Exact normalization of the two-creation coefficient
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

def coefficient (σ : ℝ) (F : Site L → Site L → Site L → E) (k l v : Site L) :=
  ((↑(g (momentum k)/𝑉 * propagator σ k l v)):ℂ) • triple F k l v

omit [NeZero L] [InnerProductSpace ℂ E] in
theorem prop_rotate (σ : ℝ) (k l v : Site L) :
    propagator σ l v k = propagator σ k l v := by
  unfold propagator sumSq
  rw [add_comm _ (height k^2),←add_assoc]

omit [NeZero L] [InnerProductSpace ℂ E] in
theorem triple_rotate (F : Site L → Site L → Site L → E) (k l v : Site L) :
    triple F l v k = triple F k l v := by unfold triple;abel

theorem distribute {G : Site L → Site L → Site L → ℝ}
    (hG : ∀ k l v, G l v k = G k l v) :
    3 * total (fun k l v => height k^2*G k l v) =
      total (fun k l v => sumSq k l v*G k l v) := by
  have ha := rotate_three (fun k l v => height k^2*G k l v)
  have hb := rotate_three (fun k l v => height l^2*G k l v)
  simp only [hG] at ha hb
  have he : total (fun k l v => sumSq k l v*G k l v) =
      total (fun k l v => height k^2*G k l v)+total (fun k l v => height l^2*G k l v)
      +total (fun k l v => height v^2*G k l v) := by
    simp only [total,sumSq,add_mul,sum_add_distrib]
  linarith only [ha,hb,he]

omit [NeZero L] [InnerProductSpace ℂ E] in
theorem prop_sq (hσ : 0 < σ) (k l v : Site L) :
    sumSq k l v * (propagator σ k l v)^2 ≤ propagator σ k l v := by
  have hh := (sq_pos_of_pos hσ).trans_le (le_max_left _ (sumSq k l v))
  refine (mul_le_mul_of_nonneg_right (le_max_right (σ^2) _) (sq_nonneg _)).trans_eq ?_
  unfold propagator
  field_simp

theorem coefficient_cost (hσ : 0 < σ) (F : Site L → Site L → Site L → E) :
    2 * total (fun k l v => ‖coefficient σ F k l v‖^2) ≤ amount σ F := by
  let G := fun k l v => propagator σ k l v ^2 * ‖triple F k l v‖^2
  have hg : ∀ k l v, G l v k = G k l v := by
    intro k l v
    unfold G
    rw [prop_rotate σ k l v,triple_rotate F k l v]
  have hv := volume_pos L
  have he : 𝑉^2 * total (fun k l v => ‖coefficient σ F k l v‖^2) =
      total (fun k l v => height k^2*G k l v) := by
    simp only [total,mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun v _ => ?_
    rw [coefficient,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,height,sq_abs]
    unfold G
    field_simp
  have ha : total (fun k l v => sumSq k l v*G k l v) ≤
      total (fun k l v => ‖triple F k l v‖^2 * propagator σ k l v) := by
    refine sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun v _ => ?_
    dsimp only [G]
    rw [←mul_assoc,mul_comm (‖triple F k l v‖^2)]
    exact mul_le_mul_of_nonneg_right (prop_sq hσ ..) (sq_nonneg _)
  rw [amount,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [he,distribute hg,ha]

end PairLog
end Moat
