module

public import Moat.GuardScale
public import Moat.SkeinBound

/-! # Simultaneous control of two local number operators
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Myrtle
open Moat.LocalTest Moat.Guard Moat.Dual Moat.Aegis Moat.Skein
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {L : ℕ} [NeZero L] {a b d : ℝ}


def scaled (a : ℝ) (B : J → X → ℂ) (j : J) := scale a (B j)

theorem single_scale (a : ℝ) (B : J → X → ℂ) (φ : Wave X) :
    localMass (scaled a B) φ = a^2*localMass B φ := by
  simp only [localMass,scaled,lower_scale,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,mul_sum]

theorem double_scale (a : ℝ) (B : J → X → ℂ) (φ : Wave X) :
    twice (scaled a B) φ = a^4*twice B φ := by
  simp only [twice,scaled,lower_scale,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem stable (G : I → X → ℂ) (v : Wave X) :
    ‖resolve G one_pos v - v‖^2 ≤ localMass G v := by
  let w := resolve G one_pos v
  have hv : w + occ G w = v := by
    simpa only [denom_apply,Complex.ofReal_one,one_smul] using solution G v one_pos
  change ‖w-v‖^2 ≤ _
  have he : ⟪w,occ G (occ G w)⟫_ℂ = ⟪occ G w,occ G w⟫_ℂ := by
    rw [occ_right,occ_left]
  rw [← hv,sub_add_cancel_left,norm_neg,← occ_mass,map_add,inner_add_left,inner_add_right,
    inner_add_right,he,Complex.add_re,Complex.add_re,Complex.add_re,inner_norm_sq,occ_mass,
    occ_mass]
  linarith only [mass_nonneg G w,mass_nonneg G (occ G w),sq_nonneg ‖occ G w‖]

theorem contract (G : I → X → ℂ) (v : Wave X) :
    ‖resolve G one_pos v‖^2 ≤ ‖v‖^2 := by
  have h := denom_square G (d:=1) (resolve G one_pos v)
  rw [solution] at h
  linarith only [h,mass_nonneg G (resolve G one_pos v),sq_nonneg ‖occ G (resolve G one_pos v)‖]

theorem moments {G : I → X → ℂ} {B : J → X → ℂ} (h : Included (scaled a B) G)
    (v : Wave X) :
    a^2*localMass B (resolve G one_pos v) + a^4*twice B (resolve G one_pos v) ≤ ‖v‖^2 := by
  have ht := pair_budget G one_pos (resolve G one_pos v)
  rw [solution,one_mul,add_comm] at ht
  rw [← single_scale,← double_scale]
  exact (add_le_add (h _) (h.twice_le _)).trans ht

end Myrtle
end Moat
