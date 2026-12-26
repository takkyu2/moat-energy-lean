module

public import Moat.GuardLeak

/-! # Quadratic forms of inverse local occupation operators
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Valve
open LocalTest Guard Moat.Dual
variable {X I J H : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype H]
    {a b c t : ℝ} {f g : X → ℂ} {F : I → X → ℂ} {G : J → X → ℂ}
    {φ ψ : Wave X}

def charge (F : I → X → ℂ) (a : ℝ) (v : Wave X) :=
  a*‖v‖^2 + localMass F v

def response (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :=
  (⟪resolve F ha v,v⟫_ℂ).re

theorem charge_nonneg (F : I → X → ℂ) (ha : 0 ≤ a) (v : Wave X) :
    0 ≤ charge F a v := add_nonneg (by positivity) (mass_nonneg _ _)

theorem response_eq (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :
    response F ha v = charge F a (resolve F ha v) := by
  rw [charge,← denom_re,solution]
  rfl

theorem response_nonneg (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :
    0 ≤ response F ha v := by rw [response_eq]; exact charge_nonneg _ ha.le _

theorem symmetry (F : I → X → ℂ) (a : ℝ) (v w : Wave X) :
    ⟪denominator F a v,w⟫_ℂ = ⟪v,denominator F a w⟫_ℂ := by
  rw [denom_apply,denom_apply,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,occ_left,occ_right]

theorem optimum (F : I → X → ℂ) (ha : 0 < a) (v w : Wave X) :
    2*(⟪w,v⟫_ℂ).re - charge F a w ≤ response F ha v := by
  have h := charge_nonneg F ha.le (resolve F ha v-w)
  rw [charge,← denom_re,map_sub,solution,inner_sub_left,inner_sub_right,inner_sub_right,
    ← symmetry,solution] at h
  simp only [Complex.sub_re] at h
  rw [← Complex.conj_re (⟪v,w⟫_ℂ),inner_conj_symm] at h
  unfold response charge
  rw [← denom_re]
  linarith only [h]

theorem optimum_eq (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :
    2*(⟪resolve F ha v,v⟫_ℂ).re - charge F a (resolve F ha v) = response F ha v := by
  rw [← response_eq,response]
  ring

omit [Fintype X] in
theorem real_part (v w : Wave X) :
    4*(⟪v,w⟫_ℂ).re ≤ 4*‖v‖^2 + ‖w‖^2 := by
  linarith only [(Complex.re_le_norm (⟪v,w⟫_ℂ)).trans (norm_inner_le_norm ..),
    sq_nonneg (2*‖v‖-‖w‖)]

theorem response_smul (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) (r : ℝ) :
    response F ha ((r:ℂ) • v) = r^2 * response F ha v := by
  simp only [response,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul,sq,mul_assoc]

theorem response_le (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :
    a*response F ha v ≤ ‖v‖^2 := by
  have he : a*‖resolve F ha v‖^2 ≤ response F ha v := by
    rw [response_eq]
    exact le_add_of_nonneg_right (mass_nonneg ..)
  have hu := norm_sub_sq (𝕜:=ℂ) ((a:ℂ) • resolve F ha v) v
  rw [inner_smul_left,Complex.conj_ofReal,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos ha,mul_pow] at hu
  change _ = _ - 2*((a:ℂ)*⟪resolve F ha v,v⟫_ℂ).re + _ at hu
  rw [Complex.re_ofReal_mul] at hu
  unfold response at *
  linarith only [hu,sq_nonneg ‖(a:ℂ) • resolve F ha v-v‖,mul_le_mul_of_nonneg_left he ha.le]

end Valve
end Moat
