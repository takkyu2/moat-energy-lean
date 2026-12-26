module

public import Moat.AegisCost

/-! # Two spatial moments from a single depleted population
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aegis

open Moat.LocalTest Moat.Guard Moat.Receiver
variable {X I J K : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype K]
  {F : I → X → ℂ} {G : J → X → ℂ} {H Q : K → X → ℂ}
  {a b c r s : ℝ}

variable {T : Module.End ℂ (Wave X)}

def ready (F : I → X → ℂ) (G : J → X → ℂ) (Q : K → X → ℂ) (ha : 0 < a)
    (T : Module.End ℂ (Wave X)) (i : I) := active F G (√a) Q ha i ∘ₗ T

theorem release (hF : Apart H F) (hG : Apart H G) (hQ : Apart H Q)
    (hT : ∀ k v, lower (H k) (T v) = T (lower (H k) v))
    (ha : 0 < a) (i : I) (k : K) (v : Wave X) :
    lower (H k) (ready F G Q ha T i v) = ready F G Q ha T i (lower (H k) v) := by
  have hh : ∀ j, overlap (H k) (chain F G (√a) Q j) = 0 := by
    rintro (j|j|j)
    · exact hF k j
    · exact hG k j
    · change overlap _ (scale (√a) (Q j)) = 0
      rw [right_scale,hQ k j,mul_zero]
  change lower (H k) (lower (F i) (resolve (chain F G (√a) Q) ha (T v))) =
    lower (F i) (resolve (chain F G (√a) Q) ha (T (lower (H k) v)))
  rw [lower_comm (H k),resolve_comm _ _ ha hh,hT]

theorem first (hF : Apart H F) (hG : Apart H G) (hQ : Apart H Q)
    (hT : ∀ k v, lower (H k) (T v) = T (lower (H k) v))
    (h : ∀ v, ‖T v‖^2 ≤ ‖v‖^2) (ha : 0 < a) (v : Wave X) :
    (∑ i, localMass H (ready F G Q ha T i v)) ≤ 1/a*localMass H v := by
  unfold localMass
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun k _ => ?_
  simp only [release hF hG hQ hT]
  exact (Receiver.limited F _ ha _).trans (mul_le_mul_of_nonneg_left (h _) (by positivity))

theorem moments (hQ : Orth Q b) (hF : Apart Q F) (hG : Apart Q G)
    (hf : Apart H F) (hg : Apart H G) (hq : Apart H Q)
    (ht : ∀ k v, lower (H k) (T v) = T (lower (H k) v))
    (hT : ∀ k v, lower (Q k) (T v) = T (lower (Q k) v))
    (h : ∀ v, ‖T v‖^2 ≤ ‖v‖^2) (ha : 0 < a) (v : Wave X)
    (hv : ∀ k, lower (H k) v = lower (Q k) v) :
    (∑ i, twice H (ready F G Q ha T i v)) ≤ (2+2*b^2)/a*localMass H v := by
  unfold twice localMass
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [sum_comm]
  have he (j : K) : T (lower (H j) (lower (H k) v)) = lower (Q j) (T (lower (H k) v)) := by
    rw [lower_comm (H j),hv j,hT,lower_comm (Q j)]
  simp only [release hf hg hq ht]
  simp only [ready,LinearMap.comp_apply,he]
  exact (natural_cost hQ hF hG ha (T (lower (H k) v))).trans
    (mul_le_mul_of_nonneg_left (h _) (by positivity))

end Aegis
end Moat
