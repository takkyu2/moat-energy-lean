module

public import Moat.SillSplit

/-! # Control of the inverse factor on the reflected disks
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sill
open Moat.Chords Moat.Shear Moat.Spectral Moat.Plateau
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
variable {o : Bool} {i j : Site L} {w a u R H : ℝ}
local notation "𝒴" => Aperture.disk L r
local notation "𝒲" => Aperture.disk L (r+16*s)
variable {m f h g₀ μ : Site L → ℝ} {U : Bool → Site L → ℝ}

theorem reach (hk : takeIn α 𝒴 𝒲 m o j k ≠ 0) :
    m k ≠ 0 ∧ back 𝒴 𝒲 j k ≠ 0 ∧ gap k (-j) ≤ 2*(r+16*s) := by
  have hb := right_ne_zero_of_mul hk
  exact ⟨fun hm => hk (by simp [takeIn,hm]),hb,(back_live hb).2⟩

theorem take_sq (h : Plateau.Window s r ε Z) (hα : 0 < α) (he : 0 ≤ ε)
    (hh : 2*(r+16*s) ≤ ε*α) (m : Site L → ℝ) (o : Bool) (k : Site L) :
    ∑ j, (takeIn α 𝒴 𝒲 m o j k)^2 ≤ (1+ε)^2*(m k ^ 2 / toll α o k) := by
  have ht := toll_pos hα o k
  have hn : 0 ≤ (1+ε)*(m k ^ 2 / toll α o k) := by positivity
  rw [sq (1+ε),mul_assoc (1+ε),mul_comm (1+ε) ((1+ε)*_)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (back_sq h.pos h.rel k) hn)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hk : takeIn α 𝒴 𝒲 m o j k = 0
  · rw [hk,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hn (sq_nonneg _)
  have hi := reciprocal he hh (reach hk).2.1 o
  rw [takeIn,mul_pow,div_pow,root_sq hα]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [←mul_div_assoc,div_le_div_iff₀ (toll_pos hα o j) ht]
  exact (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans_eq (by ring)

theorem take_area (h : Plateau.Window s r ε Z) (hα : 0 < α) (he : 0 ≤ ε)
    (hh : 2*(r+16*s) ≤ ε*α) (m : Site L → ℝ) (o : Bool) :
    ∑ j, area (takeIn α 𝒴 𝒲 m o j) ≤ (1+ε)^2*∑ k, m k ^ 2 / toll α o k := by
  unfold area
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun k _ => take_sq h hα he hh m o k

end Sill
end Moat
