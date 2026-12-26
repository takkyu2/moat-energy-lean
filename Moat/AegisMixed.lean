module

public import Moat.AegisAverage

/-! # The two successive annihilations can have different spatial centers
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

variable {T : Module.End ℂ (Wave X)} {U : K → X → ℂ}

theorem mixed (hQ : Orth Q b) (hF : Apart Q F) (hG : Apart Q G)
    (hf : Apart H F) (hg : Apart H G) (hq : Apart H Q)
    (hf' : Apart U F) (hg' : Apart U G) (hq' : Apart U Q)
    (ht' : ∀ k v, lower (U k) (T v) = T (lower (U k) v))
    (ht : ∀ k v, lower (H k) (T v) = T (lower (H k) v))
    (hT : ∀ k v, lower (Q k) (T v) = T (lower (Q k) v))
    (h : ∀ v, ‖T v‖^2 ≤ ‖v‖^2) (ha : 0 < a) (v : Wave X)
    (hv : ∀ k, lower (H k) v = lower (Q k) v) :
    (∑ i, ∑ z, localMass H (lower (U z) (ready F G Q ha T i v))) ≤ (2+2*b^2)/a*localMass U v := by
  unfold localMass
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [sum_comm]
  have he (j : K) : T (lower (H j) (lower (U k) v)) = lower (Q j) (T (lower (U k) v)) := by
    rw [lower_comm (H j),hv j,hT,lower_comm (Q j)]
  simp only [release hf' hg' hq' ht',release hf hg hq ht]
  simp only [ready,LinearMap.comp_apply,he]
  exact (natural_cost hQ hF hG ha (T (lower (U k) v))).trans
    (mul_le_mul_of_nonneg_left (h _) (by positivity))

end Aegis
end Moat
