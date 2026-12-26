module

public import Moat.FluxRow

/-! # The orientation sum is paid once after returning to the spectator variable
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Flux

open Moat.Chords Moat.Mirror
variable {L : ℕ} [NeZero L] {I J H E : Type} [Fintype I] [Fintype J] [Fintype H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {k q v P : Site L} {r t w u a b e δ σ α d B D : ℝ}
  {W : Site L → J × H → ℝ} {Q : J → H → Site L → ℝ}
  {M : Site L → Site L → J → ℝ} {T : Skein.Input L J E} {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L

open Moat.PairLog Moat.Shear
variable {z : Site L → ℝ} {R : Site L → Site L → ℝ} {A : ℝ}

theorem witness (h : source (collapse W Q) T P v ≠ 0) :
    ∃ j h, W P (j,h) ≠ 0 ∧ Q j h v ≠ 0 := by
  by_contra! he
  apply h
  have hv (j : J) : collapse W Q P v j = 0 := by
    exact sum_eq_zero fun i _ => by
      by_cases hx : W P (j,i) = 0
      · rw [hx,zero_mul]
      rw [he j i hx,mul_zero]
  simp [source,hv]

theorem point (ha : 0 ≤ a) (hw : 0 < w) (hw' : w ≤ 1) (hσ : 0 < σ) (hA : 0 ≤ A)
    (ht : 0 < t) (ht' : t ≤ 1)
    (h : ∀ j h, W P (j,h) ≠ 0 → Q j h v ≠ 0 →
      t ≤ r ∧ r ≤ 1 ∧ ∑ i, W P i ^ 2 ≤ A*π*r) (T : Skein.Input L J E) :
    (price r σ w v+3*a)*‖source (collapse W Q) T P v‖^2 ≤
      A*(tariff a σ w t v*∑ i, ‖entry Q T P v i‖^2) := by
  by_cases hx : source (collapse W Q) T P v = 0
  · rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg hA (mul_nonneg (tariff_pos ha hw hw' hσ ht ht' v)
      (sum_nonneg fun _ _ => sq_nonneg _))
  obtain ⟨j,i,hj,hi⟩ := witness hx
  obtain ⟨htr,hr,hp⟩ := h j i hj hi
  have hn := price_pos ha hw hw' hσ (ht.trans_le htr) hr v
  have ht₀ := mul_le_mul_of_nonneg_left (buy ha ht htr hr σ w v) hA
  refine (mul_le_mul_of_nonneg_left (diagonal W Q T P v) hn).trans ?_
  rw [←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left hp hn).trans (by linarith only [ht₀])

theorem estimate (ha : 0 ≤ a) (hw : 0 < w) (hw' : w ≤ 1) (hσ : 0 < σ) (hA : 0 ≤ A)
    (hz : ∀ v, 0 < z v ∧ z v ≤ 1)
    (h : ∀ P v j h, W P (j,h) ≠ 0 → Q j h v ≠ 0 →
      z v ≤ R P v ∧ R P v ≤ 1 ∧ ∑ i, W P i ^ 2 ≤ A*π*(R P v))
    (hb : ∀ j, tally (fun v => tariff a σ w (z v) v) Q j ≤ B)
    (T : Skein.Input L J E) :
    (∑ v, ∑ P, (price (R P v) σ w v+3*a)*‖source (collapse W Q) T P v‖^2) ≤
      A*(B*∑ y, ∑ j, ‖T y j‖^2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Flux.weighted Q T hb) hA)
  simp only [mul_sum]
  refine sum_le_sum fun v _ => sum_le_sum fun P _ => ?_
  simpa only [mul_sum] using point ha hw hw' hσ hA (hz v).1 (hz v).2 (h P v) T

end Flux
end Moat
