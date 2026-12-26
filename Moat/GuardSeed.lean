module

public import Moat.GuardGram

/-! # Cost of lowerings through the local two-particle test
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Guard
open Moat.Dual Moat.LocalTest Moat.Record
variable {X I : Type} [Fintype X] [Fintype I] {f z : X → ℂ} {G : I → X → ℂ} {a b : ℝ}


theorem seed_lower (ha : 0 < a) (f : X → ℂ) (ψ : Wave X) :
    ‖lower f (seed f ha ψ)‖^2 ≤ ‖lower f ψ‖^2 := by
  have he := congrArg (fun v : Wave X => (⟪seed f ha ψ,v⟫_ℂ).re) (seed_identity f ha ψ)
  rw [← raise_adj,inner_add_right,inner_smul_right,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,pop_pos,inner_norm_sq] at he
  have h₀ := sq_nonneg ‖raise f (seed f ha ψ) - lower f ψ‖
  rw [norm_sub_sq (𝕜:=ℂ),raise_norm_sq] at h₀
  change RCLike.re (⟪raise f (seed f ha ψ), lower f ψ⟫_ℂ) = _ at he
  rw [he] at h₀
  linarith only [h₀,mul_nonneg ha.le (sq_nonneg ‖seed f ha ψ‖),
    mul_nonneg (weight_nonneg f) (sq_nonneg ‖seed f ha ψ‖)]

theorem commutate (ha : 0 < a) (f z : X → ℂ) (ψ : Wave X) :
    lower z (seed f ha ψ) =
      seed f ha (lower z ψ - overlap z f • lower f (resolve (fun _ : Unit => f) ha ψ)) := by
  let U := fun _ : Unit => f
  have he : lower z (resolve U ha ψ) =
      resolve U ha (lower z ψ - overlap z f • lower f (resolve U ha ψ)) := by
    apply denom_injective U ha
    rw [solution,eq_sub_iff_add_eq]
    have hh := lower_denom (d:=a) U (resolve U ha ψ) z
    rw [solution,Fintype.sum_unique] at hh
    exact hh.symm
  change lower z (lower f (lower f (resolve U ha ψ))) = _
  rw [lower_comm z,lower_comm z,he]
  rfl

theorem through (hf : weight f ≤ a) (ha : 0 < a) (z : X → ℂ) (ψ : Wave X) :
    ‖lower z (seed f ha ψ)‖^2 ≤
      2*‖lower z ψ‖^2 + 2*(‖overlap z f‖^2/a)*‖ψ‖^2 := by
  let U := fun _ : Unit => f
  have h₀ : a*‖lower f (resolve U ha ψ)‖^2 ≤ ‖ψ‖^2 := by
    simpa only [solution,localMass,Fintype.sum_unique] using mass_charge U (resolve U ha ψ) ha
  rw [commutate]
  refine (seed_bound hf ha _).trans ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ..) 2).trans ?_
  rw [norm_smul]
  have he := mul_le_mul_of_nonneg_left ((le_div_iff₀' ha).mpr h₀)
    (sq_nonneg ‖overlap z f‖)
  linarith only [sq_nonneg (‖lower z ψ‖ - ‖overlap z f‖*‖lower f (resolve U ha ψ)‖),
    he, show ‖overlap z f‖^2*(‖ψ‖^2/a) = ‖overlap z f‖^2/a*‖ψ‖^2 by ring]

end Guard
end Moat
