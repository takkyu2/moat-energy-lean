module

public import Moat.Dimer
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Unnormalized ℓ¹ and ℓ² bounds for the variational kernels
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {X : Type} [Fintype X]

theorem rms_toLp (f : X → ℂ) : rms f = ‖WithLp.toLp 2 f‖ :=
  (PiLp.norm_eq_of_L2 _).symm

theorem rms_add (f g : X → ℂ) : rms (f + g) ≤ rms f + rms g := by
  simp only [rms_toLp,WithLp.toLp_add]
  exact norm_add_le _ _

theorem size_add (f g : X → ℂ) : size (f + g) ≤ size f + size g := by
  rw [size,size,size,←sum_add_distrib]
  exact sum_le_sum fun _ _ => norm_add_le _ _

theorem rms_smul (z : ℂ) (f : X → ℂ) : rms (z • f) = ‖z‖ * rms f := by
  simp only [rms_toLp,WithLp.toLp_smul,norm_smul]

theorem size_smul (z : ℂ) (f : X → ℂ) : size (z • f) = ‖z‖ * size f := by
  simp only [size,Pi.smul_apply,norm_smul,mul_sum]

theorem rms_equiv (f : X → ℂ) (e : X ≃ X) : rms (fun x => f (e x)) = rms f := by
  unfold rms weight
  rw [Equiv.sum_comp e (fun i => ‖f i‖ ^ 2)]

theorem size_equiv (f : X → ℂ) (e : X ≃ X) : size (fun x => f (e x)) = size f :=
  Equiv.sum_comp e (fun i => ‖f i‖)

theorem rms_mono {f g : X → ℂ} (h : ∀ i, ‖f i‖ ≤ ‖g i‖) : rms f ≤ rms g :=
  sqrt_le_sqrt (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _)

theorem rms_mul {f g : X → ℂ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, ‖g i‖ ≤ a) :
    rms (f*g) ≤ rms f * a := by
  rw [mul_comm (rms f),←show ‖(a : ℂ)‖ = a by simp [abs_of_nonneg ha],←rms_smul]
  apply rms_mono
  intro i
  simp only [Pi.mul_apply,Pi.smul_apply,norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ha,mul_comm a]
  exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

theorem size_mul (f g : X → ℂ) : size (f*g) ≤ rms f * rms g := by
  simp only [size,Pi.mul_apply,norm_mul]
  exact sum_mul_le_sqrt_mul_sqrt _ _ _

theorem size_mul' {f g : X → ℂ} {a : ℝ} (h : ∀ i, ‖g i‖ ≤ a) :
    size (f*g) ≤ size f * a := by
  simp only [size,Pi.mul_apply,norm_mul,sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

theorem size_neg (f : X → ℂ) : size (-f) = size f := by simp [size]
theorem rms_neg (f : X → ℂ) : rms (-f) = rms f := by simp [rms,weight]
theorem size_sub (f g : X → ℂ) : size (f - g) ≤ size f + size g := by
  rw [sub_eq_add_neg]
  exact (size_add _ _).trans_eq (by rw [size_neg])
theorem rms_sub (f g : X → ℂ) : rms (f - g) ≤ rms f + rms g := by
  rw [sub_eq_add_neg]
  exact (rms_add _ _).trans_eq (by rw [rms_neg])

end HC
end Moat
