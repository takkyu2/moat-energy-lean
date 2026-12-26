module

public import Moat.AegisPull

/-! # Column estimate for the guarded record on already lowered input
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

theorem guard_cost (hs : 0 < s) (ha : 0 < a)
    (F : I → X → ℂ) (G : J → X → ℂ) (Q : K → X → ℂ) (v : Wave X) :
    localMass Q (resolve (chain F G s Q) ha v) ≤ 1/(a*s^2)*‖v‖^2 := by
  let R := resolve (chain F G s Q) ha
  have he : Included (scaled s Q) (chain F G s Q) :=
    (right G (scaled s Q)).trans (right F _)
  have hg := (mul_le_mul_of_nonneg_left (he (R v)) ha.le).trans
    (mass_charge _ (R v) ha)
  rw [scale_mass] at hg
  unfold R at hg
  rw [solution,←mul_assoc] at hg
  rwa [one_div,le_inv_mul_iff₀ (by positivity : 0 < a*s^2)]

theorem correction_cost (hQ : Orth Q b) (hs : 0 < s) (ha : 0 < a)
    (F : I → X → ℂ) (G : J → X → ℂ) (v : Wave X) :
    let R := resolve (chain F G s Q) ha
    let A := active F G s Q ha
    (∑ k, ∑ i, ‖((s^2*weight (Q k):ℝ):ℂ) • A i (lower (Q k) (R v))‖^2) ≤
      s^2*b^2/a^2*‖v‖^2 := by
  intro R A
  have hb : (∑ k, ∑ i, ‖((s^2*weight (Q k):ℝ):ℂ) • A i (lower (Q k) (R v))‖^2) ≤
      (s^2*b)^2*(1/a*localMass Q (R v)) := by
    rw [localMass,mul_sum,mul_sum]
    refine sum_le_sum fun k _ => ?_
    simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,←mul_sum]
    rw [←mul_pow,←mul_pow (s^2) b]
    exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (weight_nonneg _))
      (mul_le_mul_of_nonneg_left (hQ.2 k) (sq_nonneg s)) 2)
      (Receiver.limited F (addGuard G s Q) ha (lower (Q k) (R v)))
      (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  refine hb.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (guard_cost hs ha F G Q v) (by positivity : 0 ≤ 1/a))
    (sq_nonneg _)).trans_eq ?_)
  field_simp

omit [Fintype I] [Fintype J] [Fintype K] in
theorem add_sq_bound (u v : Wave X) : ‖u+v‖^2 ≤ 2*‖u‖^2+2*‖v‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans ?_
  linarith only [sq_nonneg (‖u‖-‖v‖)]

theorem column (hQ : Orth Q b) (hF : Apart Q F) (hG : Apart Q G)
    (hs : 0 < s) (ha : 0 < a) (v : Wave X) :
    (∑ k, ∑ i, ‖active F G s Q ha i (lower (Q k) v)‖^2) ≤
      (2/s^2+2*s^2*b^2/a^2)*‖v‖^2 := by
  simp only [fun k i => pull hQ hF hG s ha k i v]
  refine (sum_le_sum (s:=univ) fun k _ => sum_le_sum (s:=univ) fun i _ =>
    add_sq_bound _ _).trans ?_
  simp only [sum_add_distrib,←mul_sum]
  rw [sum_comm (f:=fun k i => ‖lower (Q k) (active F G s Q ha i v)‖^2)]
  have hp := protected_sum ha hs (right G (scaled s Q)) F v
  refine (add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (correction_cost hQ hs ha F G v)
      (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  ring

theorem natural_cost (hQ : Orth Q b) (hF : Apart Q F) (hG : Apart Q G)
    (ha : 0 < a) (v : Wave X) :
    (∑ k, ∑ i, ‖active F G (√a) Q ha i (lower (Q k) v)‖^2) ≤
      (2+2*b^2)/a*‖v‖^2 := by
  refine (column hQ hF hG (sqrt_pos.mpr ha) ha v).trans_eq ?_
  rw [sq_sqrt ha.le]
  field_simp <;> ring

end Aegis
end Moat
