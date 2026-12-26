module

public import Moat.MapleCost

/-! # Commuting a slowly varying linear map through the angular frame
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Maple
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral Moat.Pane Moat.Axial
variable {L : ℕ} [NeZero L] {x y z u i j k l p q : Site L}
    {r t s α A B C d a b : ℝ} {Z Y W : Finset (Site L)} {f g σ : Site L → ℝ}
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
local notation "𝑉" => volume L
local notation "𝑷" => Pane.kernel
local notation "𝒲" => Axial.window

open Moat.Sieve
variable {T : Site L → E →ₗ[ℂ] F}
local notation "ℱ" => Screen.χ W s
local notation "ℳ" => (10^19*(s/r))

def smear (σ : Site L → ℝ) (T : Site L → E →ₗ[ℂ] F) (x : Site L) :=
  ∑ z, packet σ x z • T z

theorem smear_apply (σ : Site L → ℝ) (T : Site L → E →ₗ[ℂ] F) (x : Site L) (v : E) :
    smear σ T x v = ∑ z, packet σ x z • T z v := by
  simp only [smear,LinearMap.sum_apply,LinearMap.smul_apply]

theorem smeared (σ : Site L → ℝ) (hT : ∀ z v, ‖T z v‖ ≤ ‖v‖)
    (x y : Site L) (v : E) :
    ‖smear σ T x v - smear σ T y v‖ ≤ delta σ x y * ‖v‖ := by
  rw [smear_apply,smear_apply,←sum_sub_distrib,delta,sum_mul]
  exact (norm_sum_le ..).trans (sum_le_sum fun z _ => by
    rw [←sub_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (hT z v) (norm_nonneg _))

theorem difference (T : Site L → E →ₗ[ℂ] F) (v : Site L → E) (x : Site L) :
    ∑ i, ‖T x (Sieve.smooth (entry Z i) v x) -
      Sieve.smooth (entry Z i) (fun y => T y (v y)) x‖^2 =
    ∑ y, 𝒲 Z x y * ‖T x (v y) - T y (v y)‖^2 := by
  simp only [Sieve.smooth,map_sum,map_smul,←sum_sub_distrib,←smul_sub]
  exact localized Z x (fun y => T x (v y) - T y (v y))

theorem pass (h : Frame r Z) (hw : Admissible s W) (hs : 0 < s)
    (hT : ∀ z v, ‖T z v‖ ≤ ‖v‖) (v : Site L → E) :
    ∑ i, ∑ x, ‖smear ℱ T x (Sieve.smooth (entry Z i) v x) -
      Sieve.smooth (entry Z i) (fun y => smear ℱ T y (v y)) x‖^2 ≤ ℳ*(∑ y, ‖v y‖^2) := by
  rw [sum_comm]
  simp_rw [difference]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro y _
  have hh := Axial.kernel h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (price h hw hs y) (sq_nonneg _))
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  rw [hh.sym y x,Maple.swap ℱ y x,mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (norm_nonneg _) (smeared ℱ hT x y (v y)) 2) (hh.pos x y)

end Maple
end Moat
