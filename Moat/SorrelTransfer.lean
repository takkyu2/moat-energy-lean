module

public import Moat.SorrelGate

/-! # Local transfer between the two components without charging the reserve
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sorrel
open LocalTest Guard Moat.Dual Valve
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {a : ℝ} {F : I → X → ℂ} {G : J → X → ℂ}


theorem add_mass (F : I → X → ℂ) (v w : Wave X) :
    localMass F (v+w) = localMass F v + localMass F w +
      2*(⟪occ F v,w⟫_ℂ).re := by
  rw [← occ_mass,map_add,inner_add_left,inner_add_right,inner_add_right,
    Complex.add_re,Complex.add_re,Complex.add_re,occ_mass,occ_mass,
    ← Complex.conj_re (⟪w,occ F v⟫_ℂ),inner_conj_symm,occ_right,← occ_left]
  ring

theorem sub_mass (F : I → X → ℂ) (v w : Wave X) :
    localMass F (v-w) = localMass F v + localMass F w -
      2*(⟪occ F v,w⟫_ℂ).re := by
  rw [sub_eq_add_neg,add_mass,inner_neg_right,Complex.neg_re]
  simp only [localMass,map_neg,norm_neg]
  ring

theorem cross_sq (h : Apart F G) (v : Wave X) :
    0 ≤ (⟪occ F (occ F v),occ G v⟫_ℂ).re := by
  rw [occ_right,Complex.re_sum]
  apply sum_nonneg
  intro j _
  rw [h.lower,h.lower,occ_left,← occ_right,inner_norm_sq]
  positivity

theorem transfer (h : Apart F G) (ha : 0 < a) (v : Wave X) :
    4*a*‖gate F G ha v‖^2 +
      localMass F (gate F G ha v - (a:ℂ) • resolve (join F G) ha v) ≤
    localMass F v := by
  let u := resolve (join F G) ha v
  have he : occ F u + (a:ℂ) • u + occ G u = v := by
    rw [add_comm (occ F u)]
    exact (total F G a u).symm.trans (solution ..)
  change 4*a*‖occ F u‖^2 + localMass F (occ F u - (a:ℂ) • u) ≤ _
  conv => rhs;rw [← he]
  rw [add_mass,add_mass,sub_mass,map_add,map_smul,inner_add_left,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,Complex.add_re,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,occ_left,← occ_right,inner_norm_sq]
  linarith only [mass_nonneg F (occ G u),cross_sq h u,mul_nonneg ha.le (h.cross u)]

theorem cap (h : Apart F G) (ha : 0 < a) (v : Wave X) :
    4*a*localMass F (resolve (join F G) ha v) +
      ‖v - (2:ℂ) • gate F G ha v‖^2 ≤ ‖v‖^2 := by
  have he := scarcity F G ha v
  linarith only [he,h.cross (resolve (join F G) ha v)]

end Sorrel
end Moat
