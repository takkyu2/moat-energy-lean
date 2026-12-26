module

public import Moat.MyrtleLocal

/-! # A local resolvent acting on multiplier inputs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Myrtle
open Moat.LocalTest Moat.Guard Moat.Dual Moat.Aegis Moat.Skein
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {L : ℕ} [NeZero L] {a b d : ℝ}


def bank (d a b : ℝ) (H F : Site L → X → ℂ) (y : Site L) :=
  Guard.join (scaled a (crop d y H)) (scaled b (crop d y F))

def trim (d a b : ℝ) (H F : Site L → X → ℂ) (T : Input L I (Wave X)) : Input L I (Wave X) :=
  fun y i => resolve (bank d a b H F y) one_pos (T y i)

theorem raw_le (d a b : ℝ) (H F : Site L → X → ℂ) (T : Input L I (Wave X)) :
    raw (trim d a b H F T) ≤ raw T :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => contract _ _

theorem distance (d a b : ℝ) (H F : Site L → X → ℂ) (T : Input L I (Wave X)) :
    raw (trim d a b H F T - T) ≤ a^2*single d H T + b^2*single d F T := by
  simp only [raw,single,mul_sum,← sum_add_distrib,Pi.sub_apply,trim]
  refine sum_le_sum fun y _ => sum_le_sum fun i _ => ?_
  simpa only [bank,mass_join,single_scale] using stable (bank d a b H F y) (T y i)

theorem high (d a b : ℝ) (H F : Site L → X → ℂ) (T : Input L I (Wave X)) :
    a^2*single d H (trim d a b H F T) + a^4*pair d H (trim d a b H F T) ≤ raw T := by
  simp only [raw,single,pair,mul_sum,← sum_add_distrib,trim,bank]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => moments (Guard.left _ _) _

theorem allModes (d a b : ℝ) (H F : Site L → X → ℂ) (T : Input L I (Wave X)) :
    b^2*single d F (trim d a b H F T) + b^4*pair d F (trim d a b H F T) ≤ raw T := by
  simp only [raw,single,pair,mul_sum,← sum_add_distrib,trim,bank]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => moments (Guard.right _ _) _

end Myrtle
end Moat
