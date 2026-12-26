module

public import Moat.GuardSeed

/-! # The local tester with an arbitrary list in its denominator
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Guard
open Moat.Dual Moat.LocalTest Moat.Record
variable {X I : Type} [Fintype X] [Fintype I] {f z : X → ℂ} {G : I → X → ℂ} {a b : ℝ}


def core (f : X → ℂ) (G : I → X → ℂ) (ha : 0 < a) : Module.End ℂ (Wave X) :=
  (resolve (modes f G) ha) ∘ₗ (lower f) ∘ₗ seed f ha

def readout (f : X → ℂ) (G : I → X → ℂ) (ha : 0 < a) :=
  raise f ∘ₗ core f G ha

theorem core_eq (f : X → ℂ) (G : I → X → ℂ) (ha : 0 < a) (ψ : Wave X) :
    denominator (modes f G) a (core f G ha ψ) = lower f (seed f ha ψ) :=
  solution _ _ ha

theorem core_comm (ha : 0 < a) (hz : overlap z f = 0) (hg : ∀ i, overlap z (G i) = 0)
    (ψ : Wave X) :
    lower z (core f G ha ψ) = core f G ha (lower z ψ) := by
  have he : ∀ i, overlap z (modes f G i) = 0 := by
    rintro (_ | i)
    · exact hz
    exact hg i
  simp only [core,LinearMap.comp_apply,resolve_comm _ _ ha he,lower_comm z,seed_free ha hz]

theorem readout_comm (ha : 0 < a) (hz : overlap z f = 0) (hg : ∀ i, overlap z (G i) = 0)
    (ψ : Wave X) :
    lower z (readout f G ha ψ) = readout f G ha (lower z ψ) := by
  simp only [readout,LinearMap.comp_apply,lower_raise,hz,zero_smul,add_zero,core_comm ha hz hg]

theorem balance (f : X → ℂ) (G : I → X → ℂ) (ha : 0 < a) (ψ : Wave X) :
    a*‖core f G ha ψ‖^2 + ‖lower f (core f G ha ψ)‖^2 + localMass G (core f G ha ψ) =
    (⟪readout f G ha ψ,seed f ha ψ⟫_ℂ).re := by
  rw [readout,LinearMap.comp_apply,raise_adj,←core_eq f G ha ψ,denom_re,modes_mass,add_assoc]

theorem budget (hf : weight f ≤ a) (G : I → X → ℂ) (ha : 0 < a) (ψ : Wave X) :
    a*‖core f G ha ψ‖^2 + ‖lower f (core f G ha ψ)‖^2 + localMass G (core f G ha ψ) ≤
      ‖ψ‖^2 := by
  have hh : ‖readout f G ha ψ‖^2 ≤
      a*‖core f G ha ψ‖^2 + ‖lower f (core f G ha ψ)‖^2 + localMass G (core f G ha ψ) := by
    rw [readout,LinearMap.comp_apply,raise_norm_sq,add_comm (a*_)]
    exact le_add_of_le_of_nonneg (add_le_add le_rfl (mul_le_mul_of_nonneg_right hf
      (sq_nonneg _))) (mass_nonneg ..)
  have hc := (Complex.re_le_norm (⟪readout f G ha ψ,seed f ha ψ⟫_ℂ)).trans (norm_inner_le_norm ..)
  rw [←balance] at hc
  linarith only [hc,hh,sq_nonneg (‖readout f G ha ψ‖-‖seed f ha ψ‖),seed_bound hf ha ψ]

theorem readout_bound (hf : weight f ≤ a) (G : I → X → ℂ) (ha : 0 < a) (ψ : Wave X) :
    ‖readout f G ha ψ‖^2 ≤ ‖ψ‖^2 := by
  refine le_trans ?_ (budget hf G ha ψ)
  rw [readout,LinearMap.comp_apply,raise_norm_sq,add_comm (a*_)]
  exact le_add_of_le_of_nonneg (add_le_add le_rfl (mul_le_mul_of_nonneg_right hf
    (sq_nonneg _))) (mass_nonneg ..)

theorem charged (hf : weight f ≤ a) (G : I → X → ℂ) (ha : 0 < a) (ψ : Wave X) :
    a*‖core f G ha ψ‖^2 + localMass G (core f G ha ψ) ≤ ‖ψ‖^2 :=
  (add_le_add (le_add_of_nonneg_right (sq_nonneg _)) le_rfl).trans (budget hf G ha ψ)

theorem lifted_bound (hf : weight f ≤ a) (ha : 0 < a) (G : I → X → ℂ) (ψ : Wave X) :
    ∑ i, ‖raise f (lower (G i) (core f G ha ψ))‖^2 ≤ ‖lower f ψ‖^2 := by
  have he := lifted hf ha G (core f G ha ψ)
  rw [core_eq] at he
  exact he.trans (seed_lower ha f ψ)

theorem quadratic (ha : 0 < a) (f : X → ℂ) (G : I → X → ℂ) (ψ : Wave X) :
    (∑ i, ∑ j, ‖lower (G j) (lower (G i) (core f G ha ψ))‖^2) + a*localMass G (core f G ha ψ) ≤
      ‖lower f ψ‖^2 := by
  have he := pair_budget (modes f G) ha (core f G ha ψ)
  rw [core_eq,modes_mass,Fintype.sum_option] at he
  refine le_trans ?_ (he.trans (seed_lower ha f ψ))
  refine add_le_add (le_add_of_nonneg_of_le (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_le_sum ?_)) (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (sq_nonneg _)) ha.le)
  intro i _
  rw [Fintype.sum_option]
  exact le_add_of_nonneg_left (sq_nonneg _)

end Guard
end Moat
