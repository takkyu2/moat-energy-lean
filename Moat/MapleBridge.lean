module

public import Moat.MapleDouble

/-! # The residual of the angular-frame approximation in Fourier space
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

def residual (Z : Finset (Site L)) (U : Site L → Axial.Label L → F) (v : Site L → F) :=
  ∑ k, ∑ j, ‖fourier (fun x => U x j) k - (Axial.pair Z j k:ℂ) • fourier v k‖^2

theorem parse (Z : Finset (Site L)) (U : Site L → Axial.Label L → F) (v : Site L → F) :
    residual Z U v = ∑ x, ∑ j, ‖U x j - Sieve.smooth (Axial.pair Z j) v x‖^2 := by
  unfold residual
  rw [sum_comm,sum_comm (f:=fun x j => ‖U x j - Sieve.smooth (Axial.pair Z j) v x‖^2)]
  apply sum_congr rfl
  intro j _
  have hh := parseval (fun x => U x j - Sieve.smooth (Axial.pair Z j) v x)
  have he (k : Site L) :
      fourier (fun x => U x j - Sieve.smooth (Axial.pair Z j) v x) k =
      fourier (fun x => U x j) k - fourier (Sieve.smooth (Axial.pair Z j) v) k := by
    simp only [fourier,smul_sub,sum_sub_distrib]
  simpa only [he,hat_smooth] using hh

theorem bridge (h : Frame r Z) (hw : Admissible s W) (hs : 0 < s)
    (hT : ∀ z v, ‖T z v‖ ≤ ‖v‖) (v : Site L → E) (U : Site L → Axial.Label L → F) :
    residual Z U (fun y => smear ℱ T y (v y)) ≤
      2*(∑ x, ∑ j, ‖smear ℱ T x (Sieve.smooth (Axial.pair Z j) v x) - U x j‖^2) +
        8*ℳ*(∑ y, ‖v y‖^2) := by
  have h₁ := twice h hw hs hT v
  rw [sum_comm] at h₁
  rw [parse]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (add_le_add (le_refl (∑ x, ∑ j, ‖smear ℱ T x (Sieve.smooth (Axial.pair Z j) v x) - U x j‖^2)) h₁)
    (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq ?_))
  · rw [←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro x _
    rw [←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro j _
    rw [norm_sub_rev (smear _ _ _ _)]
    exact Maple.split _ _ _
  ring

end Maple
end Moat
