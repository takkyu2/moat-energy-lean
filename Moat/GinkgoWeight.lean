module

public import Moat.GinkgoProp
public import Moat.GinkgoMultiplicity

/-! # Symmetric four-leg charge including the finite-repulsion weight
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ginkgo
open Moat.Mirror Moat.Spectral Moat.Skein Moat.Aegis
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {k u l p v P : Site L} {r a σ : ℝ} {S : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑿" => Wave (Space I (Site L))
local notation "𝑽" => volume L
local notation "𝑲" => Site L

open Moat.Chords
variable {B G : Site L → Site L → Site L → Site L → E}
    {F : Site L → Site L → Site L → Site L → ℝ}
set_option maxHeartbeats 800000

def weightedSum (a σ : ℝ) (B : 𝑲 → 𝑲 → 𝑲 → 𝑲 → E) :=
  6*total fun k u l v => (1+a*height k^2)*‖coeff σ B k u l v‖^2

omit [NeZero L] in
theorem left (hσ : 0 < σ) (k u l v : 𝑲) :
    square k u l v * prop σ k u l v ≤ 1 := by
  rw [prop,←div_eq_mul_inv]
  exact (div_le_one ((sq_pos_of_pos hσ).trans_le (le_max_left ..))).mpr (le_max_right ..)

theorem pay (hσ : 0 < σ) (ha : 0 ≤ a) (B : 𝑲 → 𝑲 → 𝑲 → 𝑲 → E) :
    6*𝑽^3 * weightedSum a σ B ≤
      total (fun k u l v => (prop σ k u l v + a)*mass (orbit B) k u l v) := by
  let H := fun k u l v =>
    prop σ k u l v*((prop σ k u l v + a)*mass (orbit B) k u l v)
  have hr (k u l v : 𝑲) : H u l v k = H k u l v := by
    unfold H mass
    rw [prop_cycle,orbit_cycle]
  refine le_trans (b:=4*total (fun k u l v => height k^2*H k u l v)) ?_ ?_
  · rw [weightedSum]
    simp only [total,mul_sum]
    refine sum_le_sum fun k _ => sum_le_sum fun u _ => sum_le_sum fun l _ =>
      sum_le_sum fun v _ => ?_
    have hp := prop_pos hσ k u l v
    have hs : height k^2 ≤ square k u l v := by
      unfold square
      linarith only [sq_nonneg (height u),sq_nonneg (height l),sq_nonneg (height v)]
    have h₀ := (mul_le_mul_of_nonneg_right hs hp.le).trans (left hσ k u l v)
    have h₁ : (1+a*height k^2)*prop σ k u l v ≤ prop σ k u l v + a := by
      linarith only [mul_le_mul_of_nonneg_left h₀ ha]
    dsimp only [H,mass]
    have hl : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
    have hv := volume_pos L
    rw [coeff,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow,div_pow]
    have he : g (momentum k)^2 = height k^2 := (sq_abs _).symm
    rw [he,show (3*(L:ℝ)*𝑽)^2 = 9*𝑽^3 by unfold volume;ring]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ height k^2*‖orbit B k u l v‖^2 by positivity)]
  rw [←distribute hr]
  refine sum_le_sum fun k _ => sum_le_sum fun u _ => sum_le_sum fun l _ =>
    sum_le_sum fun v _ => ?_
  dsimp only [H,mass]
  rw [←mul_assoc]
  have := prop_pos hσ k u l v
  exact mul_le_of_le_one_left (by positivity) (left hσ k u l v)

end Ginkgo
end Moat
