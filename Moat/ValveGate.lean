module

public import Moat.ValveAverage

/-! # Contraction, signal and joint kinetic charge for a guarded record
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

def Apart (F : I → X → ℂ) (G : J → X → ℂ) : Prop :=
  ∀ i j, overlap (F i) (G j) = 0

def gate (F : I → X → ℂ) (G : J → X → ℂ) (ha : 0 < a) :=
  occ F ∘ₗ resolve (join F G) ha

def defect (F : I → X → ℂ) (G : J → X → ℂ) (ha : 0 < a) (v : Wave X) :=
  ‖v‖^2-(⟪gate F G ha v,v⟫_ℂ).re

def budget (F : I → X → ℂ) (G : J → X → ℂ) (ha : 0 < a) (v : Wave X) :=
  ‖gate F G ha v‖^2 + a*localMass F (resolve (join F G) ha v)

omit [Fintype I] [Fintype J] in
theorem Apart.flip (h : Apart F G) : Apart G F :=
  fun i j => Record.orth_rev (h j i)

omit [Fintype J] in
theorem Apart.lower (h : Apart F G) (j : J) (v : Wave X) :
    Moat.lower (G j) (occ F v) = occ F (Moat.lower (G j) v) := by
  simp only [lower_occ,h.flip j,zero_smul,sum_const_zero,add_zero]

theorem Apart.cross (h : Apart F G) (v : Wave X) :
    0 ≤ (⟪occ F v,occ G v⟫_ℂ).re := by
  rw [occ_right,Complex.re_sum]
  apply sum_nonneg
  intro j _
  rw [h.lower,occ_left,Complex.re_sum]
  exact sum_nonneg fun i _ => by rw [inner_norm_sq]; positivity

theorem total (F : I → X → ℂ) (G : J → X → ℂ) (a : ℝ) (v : Wave X) :
    denominator (join F G) a v = denominator F a v + occ G v := by
  simp only [denom_apply,occ_apply,join,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,add_assoc]

theorem missing (F : I → X → ℂ) (G : J → X → ℂ) (ha : 0 < a) (v : Wave X) :
    defect F G ha v = a*response (join F G) ha v +
      (⟪occ G (resolve (join F G) ha v),v⟫_ℂ).re := by
  have he := congrArg (fun w => (⟪w,v⟫_ℂ).re) (solution (join F G) v ha)
  rw [total,denom_apply,inner_add_left,inner_add_left,inner_smul_left,Complex.conj_ofReal,
    Complex.add_re,Complex.add_re,Complex.re_ofReal_mul,inner_norm_sq] at he
  rw [defect,gate,LinearMap.comp_apply,response]
  linarith only [he]

theorem retained (h : Apart F G) (ha : 0 < a) (v : Wave X) :
    budget F G ha v ≤ (⟪gate F G ha v,v⟫_ℂ).re := by
  let u := resolve (join F G) ha v
  have he : (a:ℂ) • u + occ F u + occ G u = v :=
    (total F G a u).symm.trans (solution ..)
  change ‖occ F u‖^2 + a*localMass F u ≤ (⟪occ F u,v⟫_ℂ).re
  conv => rhs;rw [← he]
  rw [inner_add_right,inner_add_right,inner_smul_right,Complex.add_re,Complex.add_re,
    Complex.re_ofReal_mul,inner_norm_sq,occ_left,← occ_right,occ_mass]
  linarith only [h.cross u]

theorem gate_square (h : Apart F G) (ha : 0 < a) (v : Wave X) :
    ‖gate F G ha v‖^2 ≤ (⟪gate F G ha v,v⟫_ℂ).re :=
  (le_add_of_nonneg_right (mul_nonneg ha.le (mass_nonneg ..))).trans (retained h ha v)

theorem contraction (h : Apart F G) (ha : 0 < a) (v : Wave X) : ‖gate F G ha v‖ ≤ ‖v‖ := by
  have he := (gate_square h ha v).trans
    ((Complex.re_le_norm _).trans (norm_inner_le_norm ..))
  nlinarith only [he,norm_nonneg v]

theorem absent (h : Apart F G) (ha : 0 < a) (v : Wave X) :
    ‖gate F G ha v - v‖^2 ≤ defect F G ha v := by
  rw [defect,norm_sub_sq (𝕜:=ℂ)]
  change _ - 2*(⟪gate F G ha v,v⟫_ℂ).re + _ ≤ _
  linarith only [gate_square h ha v]

theorem credit (F : I → X → ℂ) (ha : 0 < a) (v : Wave X) :
    3*a*‖v‖^2 ≤ 4*a^2*response F ha v + localMass F v := by
  let r : ℝ := (2*a)⁻¹
  have he := optimum F ha v ((r:ℂ) • v)
  have hi : localMass F ((r:ℂ) • v) = r^2*localMass F v := by
    simp only [localMass,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
      sq_abs,mul_sum]
  rw [inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,inner_norm_sq,charge,
    hi,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at he
  unfold r at he
  field_simp at he
  linarith only [he]

theorem joint (h : Apart F G) (ha : 0 < a) (v : Wave X) :
    4*a*budget F G ha v ≤ a*‖v‖^2 + localMass F v + localMass G v := by
  let u := resolve (join F G) ha v
  have hm : 0 ≤ (⟪occ G u,v⟫_ℂ).re := by
    conv => rhs;arg 1;rhs;rw [← solution (join F G) v ha]
    change 0 ≤ (⟪occ G u,denominator (join F G) a u⟫_ℂ).re
    rw [total,denom_apply,inner_add_right,inner_add_right,inner_smul_right,Complex.add_re,
      Complex.add_re,Complex.re_ofReal_mul,inner_norm_sq,occ_left,← occ_right,occ_mass]
    exact add_nonneg (add_nonneg (mul_nonneg ha.le (mass_nonneg ..)) (h.flip.cross u))
      (sq_nonneg _)
  have ht := credit (join F G) ha v
  rw [mass_join] at ht
  have hd := missing F G ha v
  rw [defect] at hd
  unfold u at hm
  linarith only [ht,congrArg (a*·) hd,mul_nonneg ha.le hm,
    mul_le_mul_of_nonneg_left (retained h ha v) ha.le]

end Valve
end Moat
