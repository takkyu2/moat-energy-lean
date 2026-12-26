module

public import Moat.AegisWindow

/-! # Simultaneous spatial estimates of the two inputs to the normal ordering bound
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aegis

open Moat.Spectral Moat.Mirror Moat.Guard
variable {L : ℕ} [NeZero L] {X I : Type} [Fintype X] [Fintype I]
    {S : Finset (Site L)} {a b r : ℝ}

open Moat.LocalTest Moat.Receiver
variable {H Q : Site L → X → ℂ} {d t u : ℝ}

variable {J K : Type} [Fintype J] [Fintype K] {F : Site L → J → X → ℂ}
    {G : Site L → K → X → ℂ} {T : Site L → Module.End ℂ (Wave X)}

def sampler (d : ℝ) (F : Site L → J → X → ℂ) (G : Site L → K → X → ℂ)
    (Q : Site L → X → ℂ) (ha : 0 < a) (T : Site L → Module.End ℂ (Wave X)) (y : Site L) :=
  ready (F y) (G y) (crop d y Q) ha (T y)

theorem through_crop (h : ∀ y z v, lower (H z) (T y v) = T y (lower (H z) v))
    (d : ℝ) (y z : Site L) (v : Wave X) :
    lower (crop d y H z) (T y v) = T y (lower (crop d y H z) v) := by
  rw [lower_crop,h,lower_crop,map_smul]

theorem spatial (hQ : Cradle.Canon Q b)
    (hF : ∀ y, Apart Q (F y)) (hG : ∀ y, Apart Q (G y))
    (hf : ∀ y, Apart H (F y)) (hg : ∀ y, Apart H (G y)) (hq : Apart H Q)
    (ht : ∀ y k v, lower (H k) (T y v) = T y (lower (H k) v))
    (hT : ∀ y k v, lower (Q k) (T y v) = T y (lower (Q k) v))
    (h : ∀ y v, ‖T y v‖^2 ≤ ‖v‖^2) (ha : 0 < a) (hd : 0 < d) (hl : 1 ≤ d*L)
    (v : Wave X) (hv : ∀ k, lower (H k) v = lower (Q k) v) :
    let V := sampler d F G Q ha T
    (∑ y, ∑ i, localMass (crop d y H) (V y i v)) ≤
        1/a*((102*d*L)^2*localMass H v) ∧
    (∑ y, ∑ i, twice (crop d y H) (V y i v)) ≤
        (2+2*b^2)/a*((102*d*L)^2*localMass H v) := by
  intro V
  have hp := average hd hl H v
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1/a))
    rw [mul_sum]
    exact sum_le_sum fun y _ => first (apart_crop (hf y) d y) (apart_crop (hg y) d y)
      (crop_apart hq d y) (through_crop ht d y) (h y) ha v
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (2+2*b^2)/a))
  rw [mul_sum]
  exact sum_le_sum fun y _ => moments (orth_crop hQ hd y)
    (apart_crop (hF y) d y) (apart_crop (hG y) d y)
    (apart_crop (hf y) d y) (apart_crop (hg y) d y) (crop_apart hq d y)
    (through_crop ht d y) (through_crop hT d y) (h y) ha v
    (fun z => by rw [lower_crop,lower_crop,hv])

theorem simple (hd : 0 < d) (hl : 1 ≤ d*L)
    (ht : ∀ y k v, lower (H k) (T y v) = T y (lower (H k) v))
    (h : ∀ y v, ‖T y v‖^2 ≤ b*‖v‖^2) (hb : 0 ≤ b) (v : Wave X) :
    (∑ y, localMass (crop d y H) (T y v)) ≤ b*((102*d*L)^2*localMass H v) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (average hd hl H v) hb)
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [localMass,localMass,mul_sum]
  exact sum_le_sum fun z _ => by rw [through_crop ht]; exact h y _

end Aegis
end Moat
