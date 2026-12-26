module

public import Moat.SorrelTransfer

/-! # A variational upper bound for the gate budget, dropping every reserve
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Olive
open LocalTest Guard Moat.Dual Valve
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {a : ℝ} {F : I → X → ℂ} {G : J → X → ℂ}

open Moat.Sorrel
variable {b : ℝ} {T : Module.End ℂ (Wave X)}

def price (F : I → X → ℂ) (a : ℝ) (v w : Wave X) :=
  a*‖v-w‖^2 + localMass F w

theorem expand (F : I → X → ℂ) (a : ℝ) (u w : Wave X) :
    localMass F (w-(a:ℂ) • u) =
      localMass F w + a^2*localMass F u - 2*a*(⟪occ F u,w⟫_ℂ).re := by
  have hm : localMass F ((a:ℂ) • u) = a^2*localMass F u := by
    simp only [localMass,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
      sq_abs,mul_sum]
  rw [sub_mass,hm,inner_smul_right,Complex.re_ofReal_mul,occ_left,← occ_right,
    ← Complex.conj_re (⟪w,occ F u⟫_ℂ),inner_conj_symm]
  ring

theorem variational (h : Apart F G) (ha : 0 < a) (v w : Wave X) :
    a*Valve.budget F G ha v + a*‖gate F G ha v-(v-w)‖^2 +
      localMass F (w-(a:ℂ) • resolve (join F G) ha v) ≤ price F a v w := by
  have ht := mul_le_mul_of_nonneg_left (retained h ha v) ha.le
  rw [price,expand,norm_sub_sq (𝕜:=ℂ) (gate F G ha v) (v-w),inner_sub_right]
  let u := resolve (join F G) ha v
  change a*Valve.budget F G ha v + a*(‖occ F u‖^2 -
    2*(⟪occ F u,v⟫_ℂ-⟪occ F u,w⟫_ℂ).re + _) + _ ≤ _
  rw [Complex.sub_re]
  simp only [Valve.budget,gate,LinearMap.comp_apply,u] at ht ⊢
  linarith only [ht]

theorem halve (h : Apart F G) (ha : 0 < a) (v : Wave X) :
    4*a*Valve.budget F G ha v + (a*‖v-(2:ℂ) • gate F G ha v‖^2 +
      localMass F (offset (join F G) ha v)) ≤ a*‖v‖^2 + localMass F v := by
  have hh := variational h ha v (((2:ℂ)⁻¹) • v)
  have hm (w : Wave X) : localMass F ((2:ℂ)⁻¹ • w) = localMass F w/4 := by
    simp only [localMass,map_smul,norm_smul,norm_inv,Complex.norm_ofNat,mul_pow,←mul_sum]
    ring
  rw [price,show v - (2:ℂ)⁻¹ • v = (2:ℂ)⁻¹ • v by module,
    show gate F G ha v - (2:ℂ)⁻¹ • v = -((2:ℂ)⁻¹ • (v-(2:ℂ) • gate F G ha v)) by module,
    show (2:ℂ)⁻¹ • v - (a:ℂ) • resolve (join F G) ha v =
      (2:ℂ)⁻¹ • offset (join F G) ha v by unfold offset;push_cast;module,
    hm,hm,norm_neg,norm_smul,norm_smul,norm_inv,Complex.norm_ofNat] at hh
  linarith only [hh]

theorem optimal (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :
    4*price F a v ((a:ℂ) • resolve F ha v) + Valve.charge F a (offset F ha v) =
      Valve.charge F a v := by
  have hm (w : Wave X) : localMass F ((a:ℂ) • w) = a^2*localMass F w := by
    simp only [localMass,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_sum]
  rw [price,hm,exact_credit,norm_sub_sq (𝕜:=ℂ),norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos ha,mul_pow,inner_smul_right]
  have hh := response_eq F ha v
  change _*(a*(‖v‖^2-2*((a:ℂ)*⟪v,resolve F ha v⟫_ℂ).re+_)+_)+_ = _
  rw [Complex.re_ofReal_mul,←Complex.conj_re (⟪v,resolve F ha v⟫_ℂ),inner_conj_symm]
  unfold response Valve.charge at *
  linarith only [congrArg (a^2*·) hh]

end Olive
end Moat
