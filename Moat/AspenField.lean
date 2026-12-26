module

public import Moat.AspenResolve

/-! # A local cutoff for the three-creation input
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aspen
open Moat.LocalTest Moat.Guard Moat.Dual Moat.Verbena Moat.Myrtle
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {G : I → X → ℂ} {B : J → X → ℂ} {L : ℕ} [NeZero L] {a b d : ℝ}
set_option maxHeartbeats 700000

open Moat.Skein (raw single pair)
open Moat.Aegis (crop)


def protect (d a : ℝ) (H : Site L → X → ℂ) (Q : Verbena.Input L J (Wave X)) :
    Verbena.Input L J (Wave X) :=
  fun y j => shield (scaled a (crop d y H)) (Q y j)

theorem raw_le (d a : ℝ) (H : Site L → X → ℂ) (Q : Verbena.Input L J (Wave X)) :
    raw (protect d a H Q) ≤ raw Q :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => (Myrtle.contract _ _).trans (Myrtle.contract _ _)

theorem distance (d a : ℝ) (H : Site L → X → ℂ) (Q : Verbena.Input L J (Wave X)) :
    raw (protect d a H Q-Q) ≤ 4*a^2*single d H Q := by
  simp only [raw,single,mul_sum,Pi.sub_apply,protect,mul_assoc]
  refine sum_le_sum fun y _ => sum_le_sum fun i _ => ?_
  rw [←single_scale]
  exact close _ _

theorem guard (d a : ℝ) (H : Site L → X → ℂ) (Q : Verbena.Input L J (Wave X)) :
    a^2*single d H (protect d a H Q) + a^4*pair d H (protect d a H Q) +
    a^6*triple d H (protect d a H Q) ≤ 2*raw Q := by
  simp only [raw,single,pair,triple,mul_sum,←sum_add_distrib,protect]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => control (fun _ => le_rfl) _

theorem capped_all (ha : 1 ≤ a) (d : ℝ) (H : Site L → X → ℂ) (Q : Verbena.Input L J (Wave X)) :
    single d H (protect d a H Q) + pair d H (protect d a H Q) + triple d H (protect d a H Q) ≤
      2*raw Q/a^2 := by
  have hp := zero_lt_one.trans_le ha
  rw [le_div_iff₀' (by positivity),mul_add,mul_add]
  refine le_trans ?_ (guard d a H Q)
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ ha (by norm_num : 2 ≤ 4)) ?_)) (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ ha (by norm_num : 2 ≤ 6)) ?_)
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => twice_nonneg _ _
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => twice_nonneg _ _

end Aspen
end Moat
