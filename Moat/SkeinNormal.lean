module

public import Moat.SkeinPosition

/-! # Reindex the one- and two-lowering costs without volume losses
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Skein

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

open Moat.LocalTest Moat.Aegis
variable {X : Type} [Fintype X] {A : Symbol L I}
    {U : Input L I (Wave X)} {H : Site L → X → ℂ}

variable {V W : Index L → Wave X} {r e : ℝ}

theorem mid (d : ℝ) (H : Site L → X → ℂ) (V : Index L → Wave X) :
    (∑ x, Cradle.mid H (center d x) (two V x)) =
      ∑ j, burden d j*localMass (crop d j.1 H) (V j) := by
  rw [←translate]
  unfold Cradle.mid
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  simp only [Cradle.row,two,center,burden,mass_crop,mul_sum,mask]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => ?_
  ring

theorem back (d : ℝ) (H : Site L → X → ℂ) (V : Index L → Wave X) :
    (∑ x, Cradle.back H (center d x) (two V x)) =
      ∑ j, burden d j*Guard.twice (crop d j.1 H) (V j) := by
  rw [←translate]
  unfold Cradle.back
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  simp only [Cradle.net,Cradle.drift,Cradle.row,two,center,burden,twice_crop,mul_sum,mask]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  ring

def firstCost (d : ℝ) (H : Site L → X → ℂ) (V : Index L → Wave X) :=
  ∑ j, burden d j*localMass (crop d j.1 H) (V j)

def pairCost (d : ℝ) (H : Site L → X → ℂ) (V : Index L → Wave X) :=
  ∑ j, burden d j*Guard.twice (crop d j.1 H) (V j)

def fee (d : ℝ) (V : Index L → Wave X) := ∑ j, burden d j*‖V j‖^2

def total (V : Index L → Wave X) := ∑ j, ‖V j‖^2

def physical (H : Site L → X → ℂ) (W V : Index L → Wave X) (x : Site L) :=
  Cradle.test H (one W x) (two V x)

theorem normal (hH : Cradle.Canon H r) (hr : 1 ≤ r) (hd : 0 < d)
    (he : 0 < e) (he' : e ≤ 1) (W V : Index L → Wave X) :
    (∑ x, ‖physical H W V x‖^2) ≤
      r*total W + 2*r^2*total V + 2*r*e*fee d V +
      (6*r^2/e)*(firstCost d H W + firstCost d H V + pairCost d H V) := by
  have hp := zero_lt_one.trans_le hr
  have h := sum_le_sum (s:=univ) fun x _ => Cradle.bound hH hr
    (w:=center d x) (fun _ => weight_min hd _) he he' (one W x) (two V x)
  simp only [Cradle.error,sum_add_distrib,←mul_sum,front,two_mass,mid,back] at h
  exact h.trans (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (one_mass W) hp.le) le_rfl) le_rfl)
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (ones hd H W) le_rfl) le_rfl)
        (by positivity)))

end Skein
end Moat
