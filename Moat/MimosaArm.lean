module

public import Moat.MimosaAxes
public import Moat.MimosaEnergy

/-! # The normalized low leg and its two complementary bounds
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mimosa
open Moat.LocalTest Moat.Guard Moat.Dual Moat.Valve Moat.Sorrel
variable {X I J K : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K]
    {F G : I → X → ℂ} {B : J → X → ℂ} {C : K → X → ℂ} {a b e : ℝ}
    {v w : Wave X}
set_option maxHeartbeats 800000


def arm (F : I → X → ℂ) (ha : 0 < a) (i : I) :=
  ((2*√a:ℝ):ℂ) • (lower (F i) ∘ₗ resolve F ha)

theorem falling (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :
    a^2*localMass F (resolve F ha v) ≤ localMass F v := by
  have h : (a:ℂ) • resolve F ha v + occ F (resolve F ha v) = v := solution F v ha
  have hh (u : Wave X) :
      a^2*localMass F u ≤ localMass F ((a:ℂ) • u + occ F u) := by
    rw [←occ_mass,←occ_mass,map_add,map_smul,inner_add_left,inner_add_right,inner_add_right,
      inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right,Complex.conj_ofReal]
    have he : ⟪u,occ F (occ F u)⟫_ℂ = ⟪occ F u,occ F u⟫_ℂ := by rw [occ_right,occ_left]
    simp only [he,Complex.add_re,Complex.re_ofReal_mul,inner_norm_sq,occ_mass]
    linarith only [mass_nonneg F (occ F u),mul_nonneg ha.le (sq_nonneg ‖occ F u‖)]
  exact (hh _).trans_eq (congrArg (localMass F) h)

theorem bill (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :
    (∑ i, ‖arm F ha i v‖^2) = 4*a*localMass F (resolve F ha v) := by
  simp only [arm,LinearMap.smul_apply,LinearMap.comp_apply,norm_smul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt ha.le,localMass,mul_sum]
  norm_num

theorem bounded (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :
    ∑ i, ‖arm F ha i v‖^2 ≤ ‖v‖^2 := by
  let u := resolve F ha v
  have h := denom_square F (d:=a) u
  rw [show denominator F a u = v from solution F v ha] at h
  have he : a^2*‖u‖^2 - 2*a*localMass F u + ‖occ F u‖^2 ≥ 0 := by
    have hh := sq_nonneg ‖(a:ℂ) • u - occ F u‖
    rw [norm_sub_sq (𝕜:=ℂ),norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      inner_smul_left,Complex.conj_ofReal] at hh
    change 0 ≤ _ - 2*((a:ℂ)*⟪u,occ F u⟫_ℂ).re + _ at hh
    rw [Complex.re_ofReal_mul,occ_mass] at hh
    linarith only [hh]
  rw [bill]
  change 4*a*localMass F u ≤ _
  linarith only [h,he]

theorem active (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :
    a*(∑ i, ‖arm F ha i v‖^2) ≤ 4*localMass F v := by
  rw [bill]
  linarith only [falling F ha v]

theorem applied (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :
    ∑ i, ‖(√a:ℂ) • arm F ha i v - lower (F i) v‖^2 =
      localMass F (offset F ha v) := by
  refine sum_congr rfl fun i _ => ?_
  rw [norm_sub_rev,offset,map_sub,map_smul,arm,LinearMap.smul_apply,LinearMap.comp_apply,smul_smul]
  rw [←Complex.ofReal_mul,mul_left_comm,←sq,sq_sqrt ha.le]

end Mimosa
end Moat
