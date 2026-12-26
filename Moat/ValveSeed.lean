module

public import Moat.ValveGate

/-! # Capturing the axis population before the total-momentum cutoff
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

open Moat.Record

abbrev Map (X : Type) := Module.End ℂ (Wave X)

structure Passive (f : X → ℂ) (T : Map X) : Prop where
  norm : ∀ v, ‖T v‖ ≤ ‖v‖
  up : ∀ v, raise f (T v) = T (raise f v)

omit [Fintype X] in
theorem ext (v w : Wave X) (h : ∀ u, ⟪v,u⟫_ℂ = ⟪w,u⟫_ℂ) : v = w := by
  have he : ‖v-w‖^2 = 0 := by rw [←inner_norm_sq,inner_sub_left,h,sub_self,Complex.zero_re]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))

theorem raise_den (F : I → X → ℂ) (a : ℝ) (hf : ∀ i, overlap f (F i) = 0) (v : Wave X) :
    raise f (denominator F a v) = denominator F a (raise f v) := by
  apply ext
  intro u
  rw [raise_adj,symmetry,symmetry F a (raise f v),raise_adj,lower_denom]
  simp only [hf,zero_smul,sum_const_zero,add_zero]

theorem raise_occ (F : I → X → ℂ) (hf : ∀ i, overlap f (F i) = 0) (v : Wave X) :
    raise f (occ F v) = occ F (raise f v) := by
  simpa only [denom_apply,Complex.ofReal_zero,zero_smul,zero_add]
    using raise_den F 0 hf v

theorem raise_resolve (F : I → X → ℂ) (ha : 0 < a) (hf : ∀ i, overlap f (F i) = 0)
    (v : Wave X) : raise f (resolve F ha v) = resolve F ha (raise f v) := by
  apply denom_injective F ha
  rw [solution,← raise_den F a hf,solution]

theorem passive (h : Apart F G) (ha : 0 < a)
    (hf : ∀ i, overlap f (F i) = 0) (hg : ∀ j, overlap f (G j) = 0) :
    Passive f (gate F G ha) := by
  refine ⟨contraction h ha,fun v => ?_⟩
  have hj : ∀ k, overlap f (join F G k) = 0 := by rintro (i|j); exact hf i; exact hg j
  rw [gate,LinearMap.comp_apply,LinearMap.comp_apply,raise_occ F hf,raise_resolve _ ha hj]

theorem Passive.comp {T U : Map X} (h : Passive f T) (h' : Passive f U) :
    Passive f (T ∘ₗ U) := by
  refine ⟨fun v => (h.norm _).trans (h'.norm v),?_⟩
  intro v
  simp only [LinearMap.comp_apply,h.up,h'.up]

theorem seed_shift (f : X → ℂ) (ha : 0 < a) (v : Wave X) :
    lower f v = raise f (seed f ha v) +
      ((a+weight f:ℝ):ℂ) • lower f (resolve (fun _ : Unit => f) ha v) := by
  let u := resolve (fun _ : Unit => f) ha v
  have he := lowered_once f a u
  have hj : rest f a u = v := solution ..
  rw [hj,rest_value,pop_value] at he
  change lower f v = raise f (lower f (lower f u)) + ((a+weight f:ℝ):ℂ) • lower f u
  rw [he]
  push_cast
  module

theorem lowering_cap (f : X → ℂ) (ha : 0 < a) (v : Wave X) :
    ‖raise f (lower f (resolve (fun _ : Unit => f) ha v))‖ ≤ ‖v‖ := by
  let F := fun _ : Unit => f
  let u := resolve F ha v
  have ht : occ F u = raise f (lower f u) := by rw [occ_apply,Fintype.sum_unique]
  rw [← ht]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have he := denom_square F u (d:=a)
  have hi : denominator F a u = v := solution ..
  rw [hi] at he
  linarith only [he,mul_nonneg ha.le (mass_nonneg F u),mul_nonneg (sq_nonneg a)
    (sq_nonneg ‖u‖)]

theorem seed_signal {T : Map X} (h : Passive f T) (ha : 0 < a) (v : Wave X) :
    (⟪T (lower f v),lower f v⟫_ℂ).re ≤
      (⟪T (seed f ha v),lower f (lower f v)⟫_ℂ).re + (a+weight f)*‖v‖^2 := by
  let u := resolve (fun _ : Unit => f) ha v
  have he : (⟪T (lower f u),lower f v⟫_ℂ).re ≤ ‖v‖^2 := by
    rw [← raise_adj,h.up,sq]
    exact ((Complex.re_le_norm _).trans (norm_inner_le_norm ..)).trans
      (mul_le_mul_of_nonneg_right ((h.norm _).trans (lowering_cap f ha v)) (norm_nonneg _))
  conv => lhs;arg 1;lhs;rw [seed_shift f ha v]
  rw [map_add,map_smul,← h.up,inner_add_left,raise_adj,inner_smul_left,Complex.conj_ofReal,
    Complex.add_re,Complex.re_ofReal_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (add_nonneg ha.le (weight_nonneg _)))

end Valve
end Moat
