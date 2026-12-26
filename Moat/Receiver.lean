module

public import Moat.PatchUniform
public import Moat.GuardLeak

/-! # A resolvent denominator guarding a whole list of outgoing creation operators
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Receiver
open Moat.Dual Moat.LocalTest Moat.Guard Moat.Mirror
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {X I K H : Type} [Fintype X] [Fintype I] [Fintype K] [Fintype H]
    {a b c d t r s : ℝ}
variable {F : I → X → ℂ} {G : J → X → ℂ} {Q : K → X → ℂ}

def arm (F : I → X → ℂ) (G : J → X → ℂ) (ha : 0 < a) (i : I) :=
  lower (F i) ∘ₗ resolve (join F G) ha

theorem mixed (F : I → X → ℂ) (G : J → X → ℂ) (ha : 0 < a) (v : Wave X) :
    (∑ i, localMass G (arm F G ha i v)) + a*(∑ i, ‖arm F G ha i v‖^2) ≤ ‖v‖^2 := by
  have hv := pair_budget (join F G) ha (resolve (join F G) ha v)
  rw [solution,mass_join] at hv
  refine le_trans ?_ hv
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mass_nonneg ..)) ha.le)
  rw [Fintype.sum_sum_type]
  refine le_trans ?_ (le_add_of_nonneg_right
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  exact sum_le_sum fun i _ => right F G _

theorem limited (F : I → X → ℂ) (G : J → X → ℂ) (ha : 0 < a) (v : Wave X) :
    ∑ i, ‖arm F G ha i v‖^2 ≤ 1/a*‖v‖^2 := by
  rw [one_div,le_inv_mul_iff₀ ha]
  exact (le_add_of_nonneg_left (sum_nonneg fun _ _ => mass_nonneg ..)).trans (mixed F G ha v)

def scaled (s : ℝ) (Q : K → X → ℂ) (k : K) := Guard.scale s (Q k)

theorem scale_mass (s : ℝ) (Q : K → X → ℂ) (v : Wave X) :
    localMass (scaled s Q) v = s^2 * localMass Q v := by
  simp only [localMass,scaled,lower_scale,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,mul_sum]

theorem protected_sum (ha : 0 < a) (hs : 0 < s) (hq : Included (scaled s Q) G)
    (F : I → X → ℂ) (v : Wave X) :
    ∑ i, localMass Q (arm F G ha i v) ≤ 1/s^2*‖v‖^2 := by
  rw [one_div,le_inv_mul_iff₀ (by positivity : 0 < s^2),mul_sum]
  simp_rw [←scale_mass]
  exact (sum_le_sum (fun _ _ => hq _)).trans ((le_add_of_nonneg_right
    (mul_nonneg ha.le (sum_nonneg fun _ _ => sq_nonneg _))).trans (mixed F G ha v))

theorem created {R : I → H → X → ℂ} (ha : 0 < a) (hs : 0 < s) (hb : 0 ≤ b)
    (hq : Included (scaled s Q) G) (hr : ∀ i, Included (R i) Q)
    (ht : ∀ i, ∑ j, weight (R i j) ≤ b)
    (F : I → X → ℂ) (v : Wave X) :
    ∑ i, ∑ j, ‖raise (R i j) (arm F G ha i v)‖^2 ≤ (1/s^2+b/a)*‖v‖^2 := by
  simp only [raise_norm_sq,sum_add_distrib,←sum_mul]
  rw [add_mul,div_eq_mul_one_div b,mul_assoc b]
  refine add_le_add ((sum_le_sum (fun i _ => hr i _)).trans (protected_sum ha hs hq F v)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (limited F G ha v) hb)
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ht i) (sq_nonneg _)

end Receiver
end Moat
