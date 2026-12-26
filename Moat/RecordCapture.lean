module

public import Moat.RecordOps

/-! # Retaining the local population after adding a record to the test
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Record
open Moat.Dual Moat.LocalTest

variable {X : Type} [Fintype X] {f g z : X → ℂ} {a b : ℝ}


theorem lowered_once (f : X → ℂ) (a : ℝ) (φ : Wave X) :
    lower f (rest f a φ) =
      rest f a (lower f φ) + (weight f : ℂ) • lower f φ := by
  rw [rest_value,map_add,map_smul,pop_value,lower_raise,overlap_self,rest_value,pop_value,add_assoc]

theorem lowered_twice (f : X → ℂ) (a : ℝ) (φ : Wave X) :
    lower f (lower f (rest f a φ)) =
      pop f (lower f (lower f φ)) + ((a+2*weight f:ℝ):ℂ) • lower f (lower f φ) := by
  rw [lowered_once,map_add,map_smul,lowered_once,rest_value]
  push_cast
  module

theorem seed_identity (f : X → ℂ) (ha : 0 < a) (ψ : Wave X) :
    lower f (lower f ψ) =
      pop f (seed f ha ψ) + ((a+2*weight f:ℝ):ℂ) • seed f ha ψ := by
  have he := lowered_twice f a (resolve (fun _ : Unit => f) ha ψ)
  rw [rest,solution] at he
  exact he

theorem projection_loss (ho : overlap f g = 0) (ha : 0 < a) (v : Wave X) :
    (⟪rest g a v,pop f (total f g a v)⟫_ℂ).re ≤
      (⟪total f g a v,rest g a (total f g a v)⟫_ℂ).re := by
  have hp := total_pos f g ha (rest g a v)
  rw [←total_comm ho] at hp
  have he : ⟪rest g a v,total f g a (total f g a v)⟫_ℂ =
      ⟪total f g a v,rest g a (total f g a v)⟫_ℂ := by
    rw [←total_sym,←total_comm ho,rest_sym]
  rw [total_value f g a (total f g a v),inner_add_right] at he
  have hh := congrArg Complex.re he
  rw [Complex.add_re] at hh
  linarith only [hp,hh]

theorem missing (f g : X → ℂ) (ha : 0 < a) (ψ : Wave X) :
    seed f ha ψ - witness f g ha ψ = rest g a (stem f g ha ψ) := by
  have he : total f g a (stem f g ha ψ) = seed f ha ψ := cancel f g ha (seed f ha ψ)
  rw [total_value] at he
  exact sub_eq_iff_eq_add.mpr (he.symm.trans (add_comm ..))

theorem missing_cost (ho : overlap f g = 0) (hf : weight f ≤ a)
    (ha : 0 < a) (ψ : Wave X) :
    (⟪seed f ha ψ - witness f g ha ψ,pop f (seed f ha ψ)⟫_ℂ).re ≤
      a*‖ψ‖^2 + ‖lower g ψ‖^2 := by
  have he := projection_loss ho ha (inverse f g ha (seed f ha ψ))
  rw [cancel] at he
  rw [missing]
  refine he.trans ?_
  rw [rest,denom_re,localMass,Fintype.sum_unique,seed_free ha (orth_rev ho)]
  exact add_le_add (mul_le_mul_of_nonneg_left (seed_bound hf ha ψ) ha.le)
    (seed_bound hf ha _)

theorem missing_inner (ho : overlap f g = 0) (hf : weight f ≤ a)
    (ha : 0 < a) (ψ : Wave X) :
    (⟪seed f ha ψ - witness f g ha ψ,seed f ha ψ⟫_ℂ).re ≤ ‖ψ‖^2 := by
  rw [inner_sub_left,Complex.sub_re,inner_norm_sq]
  have he : 0 ≤ (⟪witness f g ha ψ,seed f ha ψ⟫_ℂ).re := by
    let v := stem f g ha ψ
    have hs : total f g a v = seed f ha ψ := cancel f g ha (seed f ha ψ)
    change 0 ≤ (⟪pop f v,seed f ha ψ⟫_ℂ).re
    rw [←hs,total_value,rest_value,inner_add_right,inner_add_right,inner_smul_right,
      pop_inner ho,pop_sym f v v,Complex.add_re,Complex.add_re,Complex.mul_re,Complex.ofReal_im,
      Complex.ofReal_re,zero_mul,sub_zero,pop_pos,inner_norm_sq,inner_norm_sq]
    positivity
  exact (sub_le_self _ he).trans (seed_bound hf ha ψ)

theorem capture (ho : overlap f g = 0) (hf : weight f ≤ a)
    (ha : 0 < a) (ψ : Wave X) :
    ‖lower f ψ‖^2 ≤ 2*(⟪witness f g ha ψ,lower f (lower f ψ)⟫_ℂ).re +
      12*a*‖ψ‖^2 + 2*‖lower g ψ‖^2 := by
  have hh : (⟪seed f ha ψ - witness f g ha ψ,lower f (lower f ψ)⟫_ℂ).re ≤
      4*a*‖ψ‖^2 + ‖lower g ψ‖^2 := by
    rw [seed_identity f ha ψ,inner_add_right,inner_smul_right,Complex.add_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    refine (add_le_add (missing_cost ho hf ha ψ) (mul_le_mul_of_nonneg_left
      (missing_inner ho hf ha ψ) (by have := weight_nonneg f;positivity))).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg ‖ψ‖)]
  rw [inner_sub_left,Complex.sub_re] at hh
  linarith only [seed_capture hf ha ψ,hh]

end Record
end Moat
