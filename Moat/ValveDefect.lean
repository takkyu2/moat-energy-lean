module

public import Moat.ValveGate

/-! # Cost of independent modes added to the denominator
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

theorem charge_sum (h : Apart F G) (a : ℝ) (v : Wave X) :
    (⟪occ G v,denominator F a v⟫_ℂ).re = ∑ j, charge F a (lower (G j) v) := by
  rw [occ_left,Complex.re_sum]
  apply sum_congr rfl
  intro j _
  rw [lower_denom]
  simp only [h.flip j,zero_smul,sum_const_zero,add_zero,denom_re,charge]

theorem nuisance (h : Apart F G) (ha : 0 < a) (v : Wave X) :
    (⟪occ G (resolve (join F G) ha v),v⟫_ℂ).re ≤
      ∑ j, response F ha (lower (G j) v) := by
  let w := resolve (join F G) ha v
  have he : denominator F a w + occ G w = v :=
    (total F G a w).symm.trans (solution ..)
  have hh : (⟪occ G w,v⟫_ℂ).re =
      ∑ j, charge F a (lower (G j) w) + ‖occ G w‖^2 := by
    conv => lhs;rw [← he]
    rw [inner_add_right,Complex.add_re,charge_sum h,inner_norm_sq]
  have hi := sum_le_sum (s:=univ) fun j _ =>
    optimum F ha (lower (G j) v) (lower (G j) w)
  rw [sum_sub_distrib,← mul_sum,← Complex.re_sum,← occ_left] at hi
  change (⟪occ G w,v⟫_ℂ).re ≤ _
  linarith only [hh,hi,sq_nonneg ‖occ G w‖]

theorem defect_le (h : Apart F G) (ha : 0 < a) (v : Wave X) :
    defect F G ha v ≤ a*response F ha v + ∑ j, response F ha (lower (G j) v) := by
  rw [missing]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ ha.le) (nuisance h ha v)
  apply (one_mul (response _ _ _)).symm.le.trans
  refine compare _ _ ha ha zero_le_one ?_ _
  intro w
  rw [one_mul,charge,charge,mass_join]
  exact add_le_add le_rfl (le_add_of_nonneg_right (mass_nonneg _ _))

end Valve
end Moat
