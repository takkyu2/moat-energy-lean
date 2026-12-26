module

public import Moat.OnyxBound

/-! # Transferring the norm from labelled amplitudes with no loss of the leading mass
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Onyx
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


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {τ : ℝ}

omit [InnerProductSpace ℂ E] in
theorem change_sq (ht : 0 < τ) (u v : E) :
    |‖u‖^2 - ‖v‖^2| ≤ τ*(‖u‖^2+‖v‖^2)+1/τ*‖u-v‖^2 := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ ‖u‖+‖v‖ by positivity)]
  refine (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) (by positivity)).trans ?_
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add τ,←mul_assoc τ (1/τ),mul_one_div_cancel ht.ne',one_mul]
  linarith only [sq_nonneg (τ*‖u‖-‖u-v‖),sq_nonneg (τ*‖v‖-‖u-v‖),
    sq_nonneg (τ*‖u‖),sq_nonneg (τ*‖v‖)]

theorem mass_move (ht : 0 < τ) (h : Frame r Z) (U : Site L → Label L → E) (v : Site L → E) :
    |(∑ x, ∑ j, ‖U x j‖^2) - ∑ k, ‖fourier v k‖^2| ≤
      τ*((∑ x, ∑ j, ‖U x j‖^2)+∑ k, ‖fourier v k‖^2) + 1/τ*Maple.residual Z U v := by
  let u := fun k j => fourier (fun x => U x j) k
  let w := fun k j => (Axial.pair Z j k:ℂ) • fourier v k
  have h₁ : (∑ x, ∑ j, ‖U x j‖^2) = ∑ k, ∑ j, ‖u k j‖^2 := by
    rw [sum_comm,sum_comm (f:=fun k j => ‖u k j‖^2)]
    simp only [u,parseval]
  have h₂ : (∑ k, ‖fourier v k‖^2) = ∑ k, ∑ j, ‖w k j‖^2 := by
    simp only [w,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      ←sum_mul,double_sum h,one_mul]
  rw [h₁,h₂,←sum_sub_distrib,←sum_add_distrib,Maple.residual,mul_sum,mul_sum,
    ←sum_add_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun k _ => ?_
  rw [←sum_sub_distrib,←sum_add_distrib,mul_sum,mul_sum,←sum_add_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => change_sq ht (u k j) (w k j))

omit [Nonempty I] in
theorem line_sum (d a : ℝ) (V : Site L → Bool × Label L → Op I (Site L))
    (ψ : Wave (Site L)) :
    (∑ o, ∑ x, ∑ j, ‖line d a V ψ o x j‖^2) = (2*a)^2*Relay.energy d V ψ := by
  rw [sum_comm,Relay.energy,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type (f:=fun j => ‖V x j (record I d ψ)‖^2)]
  simp only [line,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_sum]

end Onyx
end Moat
