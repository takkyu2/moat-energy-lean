module

public import Moat.AsterAxis

/-! # A physical mass decomposition isolating the two exceptional sets
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aster
open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.Axial Moat.Pane
variable {L N : ℕ} [NeZero L] {k z l q u v : Site L} {i j : ZMod L} {o : Bool}
    {e b θ t x y w a d r h D R : ℝ} {Z : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑲" => Site L
local notation "𝑱" => Axial.Label L
local notation "𝑽" => volume L
set_option maxHeartbeats 700000
set_option exponentiation.threshold 6000

variable {S : Finset (Site L)} {B F : Axial.Label L → Site L → ℝ}
local notation "𝑭" => Mirror.fee (Fin 9) a

theorem mass_le (hψ : State .hard N ψ) (ht : 0 < t)
    (h : ∀ k, (∑ j, (B j k)^2) ≤ 4)
    (hg : ∀ k ∈ S, k ∈ shell L t → (∑ j, (B j k)^2) ≤ D) (hD : 0 ≤ D) :
    ∑ j, Spectral.mass ψ (B j) ≤
      D*N + 4*occ ψ (univ \ S) + 4*(kinetic ψ/t^2) := by
  have ho := occ_tail ψ ht (S:=univ \ shell L t) (fun k hk => (mem_sdiff.mp hk).2)
  rw [sum_mass]
  refine le_trans (b:=D*occ ψ univ + 4*occ ψ (univ \ S) +
    4*occ ψ (univ \ shell L t)) ?_ (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (occ_le hψ _) hD) le_rfl)
        (mul_le_mul_of_nonneg_left ho (by norm_num)))
  simp only [occ,sum_sdiff_eq_sub (subset_univ _)]
  have he (A : Finset 𝑲) : (∑ k ∈ A, ‖mode k ψ‖^2) =
      ∑ k, if k ∈ A then ‖mode k ψ‖^2 else 0 := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter]
  rw [he S,he (shell L t)]
  simp only [←sum_sub_distrib,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have hk := mul_le_mul_of_nonneg_right (h k) (sq_nonneg ‖mode k ψ‖)
  have hp := mul_nonneg hD (sq_nonneg ‖mode k ψ‖)
  by_cases h₁ : k ∈ S <;> by_cases h₂ : k ∈ shell L t
  · simp only [ite_eq_left h₁,ite_eq_left h₂,sub_self,mul_zero,add_zero]
    exact
      mul_le_mul_of_nonneg_right (hg k h₁ h₂) (sq_nonneg ‖mode k ψ‖)
  all_goals simp only [h₁,h₂,ite_true,ite_false]; linarith only [hk,hp,sq_nonneg ‖mode k ψ‖]

theorem delta_area (h : ∀ k, (∑ j, (B j k)^2) ≤ 1)
    (hs : ∀ j k, k ∉ S → B j k = 0) (hb : b^2 ≤ 1) (F : 𝑱 → 𝑲 → ℝ) :
    (∑ j, area (fun k => B j k - b*F j k)) ≤ 2*S.card + 2*∑ j, area (F j) := by
  have hu : (∑ j, area (B j)) ≤ (S.card:ℝ) := by
    unfold area
    rw [sum_comm,←one_mul (S.card:ℝ)]
    exact bounded_sum _ (fun k hk => by simp [fun j => hs j k hk]) h
  refine le_trans (b:=2*(∑ j, area (B j)) + 2*∑ j, area (F j)) ?_
    (add_le_add (by linarith only [hu]) le_rfl)
  simp only [area,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  linarith only [sq_nonneg (B j k + b*F j k),mul_le_mul_of_nonneg_right hb (sq_nonneg (F j k))]

theorem delta_sq (h : ∀ k, (∑ j, (B j k)^2) ≤ 1)
    (hf : ∀ k, (∑ j, (F j k)^2) ≤ 1) (hb : b^2 ≤ 1) (k : 𝑲) :
    (∑ j, (B j k - b*F j k)^2) ≤ 4 := by
  refine le_trans (b:=2*(∑ j, (B j k)^2)+2*(∑ j, (F j k)^2)) ?_
    (by linarith only [h k,hf k])
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  linarith only [sq_nonneg (B j k + b*F j k),mul_le_mul_of_nonneg_right hb (sq_nonneg (F j k))]

end Aster
end Moat
