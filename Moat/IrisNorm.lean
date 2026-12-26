module

public import Moat.IrisField

/-! # Stability of the two angular analyses under depletion
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Iris
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral Moat.Pane Moat.Axial
open Moat.Receiver Moat.Mirror Moat.Sieve
variable {L N : ℕ} [NeZero L] {I : Type} [Fintype I] [Nonempty I] {i : I}
    {x y z k l p q : Site L} {r t s θ α d a b R D : ℝ} {Z Y W : Finset (Site L)}
    {f g σ : Site L → ℝ} {o : Bool} {ψ : Wave (Site L)}
    {T : Mirror.Test I L} {V : Site L → Bool × Label L → Op I (Site L)}
local notation "𝑉" => volume L
local notation "𝒘" => record I d ψ
local notation "𝛘" => Screen.χ W s
local notation "𝒫" => Axial.clip Z θ t
local notation "𝑿" => Wave (Space I (Site L))


open Moat.Onyx Moat.Shear Moat.EdgeMask

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u v : Site L → E} {τ : ℝ}

theorem cost (hz : Frame r Z) (U : Site L → Label L → E) (u v : Site L → E) :
    Maple.residual Z U v ≤ 2*(Maple.residual Z U u +
      ∑ k, ‖fourier u k-fourier v k‖^2) := by
  rw [Maple.residual,Maple.residual,←sum_add_distrib,mul_sum]
  refine sum_le_sum fun k _ => ?_
  have he : (∑ j, ‖(Axial.pair Z j k:ℂ) • (fourier u k-fourier v k)‖^2) =
      ‖fourier u k-fourier v k‖^2 := by
    simp only [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,←sum_mul,
      double_sum hz,one_mul]
  rw [←he,←sum_add_distrib,mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hh := Coral.sq_add (fourier (fun x => U x j) k - (Axial.pair Z j k:ℂ) • fourier u k)
    ((Axial.pair Z j k:ℂ) • (fourier u k-fourier v k))
  simpa only [smul_sub,sub_add_sub_cancel] using hh

theorem total (ht : 0 < τ) (u v : Bool → Site L → E) :
    |(∑ o, ∑ k, ‖fourier (u o) k‖^2)-(∑ o, ∑ k, ‖fourier (v o) k‖^2)| ≤
      τ*((∑ o, ∑ k, ‖fourier (u o) k‖^2)+(∑ o, ∑ k, ‖fourier (v o) k‖^2)) +
      1/τ*(∑ o, ∑ k, ‖fourier (u o) k-fourier (v o) k‖^2) := by
  rw [←sum_sub_distrib,←sum_add_distrib,mul_sum,mul_sum,←sum_add_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun o _ => ?_
  rw [←sum_sub_distrib,←sum_add_distrib,mul_sum,mul_sum,←sum_add_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => change_sq ht _ _)

theorem compare {M U V : ℝ} (ht : 0 < τ) (hV : 0 < V)
    (h₁ : |U-V| ≤ tolerance*τ*V) (h₂ : U ≤ 4*4000000^2*V)
    (h₃ : M ≤ 4*4000000^2*V)
    (h₄ : |U-M| ≤ τ*(U+M)+1/τ*a) (ha : a ≤ 2*4000000^2*τ^2*V) :
    |M-V| ≤ (tolerance+10^15)*τ*V := by
  have h₅ : 1/τ*a ≤ 2*4000000^2*τ*V := by
    rw [one_div,inv_mul_le_iff₀ ht]
    linarith only [ha]
  apply (abs_sub_le M U V).trans
  rw [abs_sub_comm M U]
  linarith only [h₁,h₄,h₅,mul_le_mul_of_nonneg_left h₂ ht.le,
    mul_le_mul_of_nonneg_left h₃ ht.le,mul_pos ht hV]

end Iris
end Moat
