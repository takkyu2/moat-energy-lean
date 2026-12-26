module

public import Moat.ValveGate

/-! # The complete square retained by a two-family occupation gate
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


def offset (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :=
  v - ((2*a:ℝ):ℂ) • resolve F ha v

theorem exact_credit (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :
    Valve.charge F a (offset F ha v) =
    Valve.charge F a v - 4*a*(‖v‖^2 - a*response F ha v) := by
  unfold offset Valve.charge response
  rw [← denom_re,← denom_re,map_sub,map_smul,solution,inner_sub_left,inner_sub_right,
    inner_sub_right,inner_smul_right,inner_smul_left,inner_smul_left,inner_smul_right,
    ← symmetry F a (resolve F ha v) v,solution,Complex.conj_ofReal]
  simp only [Complex.sub_re,Complex.re_ofReal_mul,inner_norm_sq]
  ring

theorem split (F : I → X → ℂ) (G : J → X → ℂ) (ha : 0 < a) (v : Wave X) :
    let u := resolve (join F G) ha v
    ‖v‖^2 - a*response (join F G) ha v = budget F G ha v + ‖occ G u‖^2 +
      a*localMass G u + 2*(⟪occ F u,occ G u⟫_ℂ).re := by
  intro u
  have he : (a:ℂ) • u + occ F u + occ G u = v :=
    (total F G a u).symm.trans (solution ..)
  have h₁ : (⟪occ F u,v⟫_ℂ).re = budget F G ha v + (⟪occ F u,occ G u⟫_ℂ).re := by
    conv => lhs;rw [← he]
    rw [inner_add_right,inner_add_right,inner_smul_right,Complex.add_re,Complex.add_re,
      Complex.re_ofReal_mul,inner_norm_sq,occ_left,← occ_right,occ_mass]
    change a*localMass F u + ‖occ F u‖^2 + _ = ‖occ F u‖^2 + a*localMass F u + _
    ring
  have h₂ : (⟪occ G u,v⟫_ℂ).re = a*localMass G u + (⟪occ F u,occ G u⟫_ℂ).re + ‖occ G u‖^2 := by
    conv => lhs;rw [← he]
    rw [inner_add_right,inner_add_right,inner_smul_right,Complex.add_re,Complex.add_re,
      Complex.re_ofReal_mul,inner_norm_sq,occ_left,← occ_right,occ_mass,
      ← Complex.conj_re (⟪occ G u,occ F u⟫_ℂ),inner_conj_symm]
  have hm := missing F G ha v
  change ‖v‖^2 - (⟪occ F u,v⟫_ℂ).re = a*response (join F G) ha v + (⟪occ G u,v⟫_ℂ).re at hm
  linarith only [hm,h₁,h₂]

theorem swap (F : I → X → ℂ) (G : J → X → ℂ) (ha : 0 < a) (v : Wave X) :
    let u := resolve (join F G) ha v
    ‖v - (2:ℂ) • gate F G ha v‖^2 = ‖offset (join F G) ha v‖^2 +
      4*(a*localMass G u - (⟪occ F u,occ G u⟫_ℂ).re) := by
  intro u
  have he : (a:ℂ) • u + occ F u + occ G u = v :=
    (total F G a u).symm.trans (solution ..)
  change ‖v - (2:ℂ) • occ F u‖^2 = ‖v - ((2*a:ℝ):ℂ) • u‖^2 + _
  rw [← he,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_smul]
  let w := (a:ℂ) • u - occ F u
  rw [show (a:ℂ) • u + occ F u + occ G u - (2:ℂ) • occ F u = w + occ G u by
        unfold w;module,
      show (a:ℂ) • u + occ F u + occ G u - (2:ℂ) • (a:ℂ) • u = -(w - occ G u) by
        unfold w;module,
      norm_neg,norm_add_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ) w (occ G u)]
  have hx : (⟪w,occ G u⟫_ℂ).re = a*localMass G u - (⟪occ F u,occ G u⟫_ℂ).re := by
    unfold w
    rw [inner_sub_left,inner_smul_left,Complex.conj_ofReal,
      Complex.sub_re,Complex.re_ofReal_mul,occ_mass]
  change ‖w‖^2 + 2*(⟪w,occ G u⟫_ℂ).re + _ = ‖w‖^2 - 2*(⟪w,occ G u⟫_ℂ).re + _ + _
  linarith only [hx]

theorem identity (F : I → X → ℂ) (G : J → X → ℂ) (ha : 0 < a) (v : Wave X) :
    let u := resolve (join F G) ha v
    4*a*budget F G ha v + (a*‖v - (2:ℂ) • gate F G ha v‖^2 +
      localMass (join F G) (offset (join F G) ha v)) +
      4*a*(‖occ G u‖^2 + 3*(⟪occ F u,occ G u⟫_ℂ).re) =
    a*‖v‖^2 + localMass F v + localMass G v := by
  intro u
  have he := exact_credit (join F G) ha v
  rw [split F G ha,Valve.charge,Valve.charge, mass_join F G v] at he
  rw [swap]
  dsimp only [u] at *
  linarith only [he]

theorem joint (h : Apart F G) (ha : 0 < a) (v : Wave X) :
    4*a*budget F G ha v + (a*‖v - (2:ℂ) • gate F G ha v‖^2 +
      localMass F (offset (join F G) ha v)) ≤
    a*‖v‖^2 + localMass F v + localMass G v := by
  rw [← identity F G ha v,mass_join]
  exact (add_le_add le_rfl (add_le_add le_rfl
    (le_add_of_nonneg_right (mass_nonneg ..)))).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (h.cross _)))))


theorem scarcity (F : I → X → ℂ) (G : J → X → ℂ) (ha : 0 < a) (v : Wave X) :
    let u := resolve (join F G) ha v
    ‖v‖^2 - 4*a*localMass F u =
      ‖v - (2:ℂ) • gate F G ha v‖^2 + 4*(⟪occ F u,occ G u⟫_ℂ).re := by
  intro u
  have he : (a:ℂ) • u + occ F u + occ G u = v :=
    (total F G a u).symm.trans (solution ..)
  have hx : (⟪v,occ F u⟫_ℂ).re = a*localMass F u + ‖occ F u‖^2 + (⟪occ F u,occ G u⟫_ℂ).re := by
    conv => lhs;rw [← he]
    rw [inner_add_left,inner_add_left,inner_smul_left,Complex.conj_ofReal,Complex.add_re,
      Complex.add_re,Complex.re_ofReal_mul,inner_norm_sq,occ_mass,
      ← Complex.conj_re (⟪occ G u,occ F u⟫_ℂ),inner_conj_symm]
  change _ = ‖v - (2:ℂ) • occ F u‖^2 + _
  rw [norm_sub_sq (𝕜:=ℂ),inner_smul_right,norm_smul,Complex.norm_ofNat]
  change _ = ‖v‖^2 - 2*((2:ℂ)*⟪v,occ F u⟫_ℂ).re + _ + _
  norm_num [Complex.mul_re]
  linarith only [hx]

theorem gain (h : Apart F G) (ha : 0 < a) (v : Wave X) :
    4*a*‖gate F G ha v‖^2 + localMass F (offset (join F G) ha v) ≤
    localMass F v + localMass G v := by
  have he := identity F G ha v
  dsimp only [Valve.budget] at he
  rw [mass_join] at he
  have ht := congrArg (a*·) (scarcity F G ha v)
  let u := resolve (join F G) ha v
  linarith only [he,ht,mass_nonneg G (offset (join F G) ha v),
    mul_nonneg ha.le (h.cross u),mul_nonneg ha.le (sq_nonneg ‖occ G u‖)]

end Sorrel
end Moat
