module

public import Moat.VerbenaMoments
public import Moat.SumacNormal
public import Moat.SkeinPad

/-! # Reindex the three creation positions about the kinetic leg
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Verbena

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

open Moat.LocalTest Moat.Aegis
variable {X : Type} [Fintype X] {A : Symbol L I}
    {U : Input L I (Wave X)} {H : Site L → X → ℂ}

open Moat.Skein (center one two)
variable {W V : Skein.Index L → Wave X} {T : Index L → Wave X} {r e : ℝ}
set_option maxHeartbeats 800000


def three (T : Index L → Wave X) (x i j l : Site L) := T (x,i-x,j-x,l-x)

theorem translate (G : Index L → ℝ) :
    (∑ x, ∑ i, ∑ j, ∑ l, G (x,i-x,j-x,l-x)) = ∑ w, G w := by
  simp only [Fintype.sum_prod_type (α₁:=Site L)]
  refine sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun i => ?_
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun j => ?_
  exact Equiv.sum_comp (Equiv.subRight x) (fun l => G (x,i-x,j-x,l))

omit [Fintype X] in
theorem three_mass (T : Index L → Wave X) :
    (∑ x, Sumac.amount (three T x)) = ∑ j, ‖T j‖^2 :=
  translate fun j => ‖T j‖^2

omit [Fintype X] in
theorem surface (d : ℝ) (T : Index L → Wave X) :
    (∑ x, Sumac.surface (center d x) (three T x)) = ∑ j, burden d j*‖T j‖^2 := by
  rw [←translate]
  simp only [Sumac.surface,Cradle.front,center,three,burden,mul_sum,mul_assoc]

theorem first (d : ℝ) (H : Site L → X → ℂ) (T : Index L → Wave X) :
    (∑ x, Sumac.first H (center d x) (three T x)) =
      ∑ j, burden d j*localMass (crop d j.1 H) (T j) := by
  rw [←translate]
  simp only [Sumac.first_eq,Cradle.mid,Cradle.row,three,center,burden,mass_crop,mul_sum,mask]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => ?_
  ring

theorem second (d : ℝ) (H : Site L → X → ℂ) (T : Index L → Wave X) :
    (∑ x, Sumac.second H (center d x) (three T x)) =
      ∑ j, burden d j*Guard.twice (crop d j.1 H) (T j) := by
  rw [←translate]
  simp only [Sumac.second_eq,Cradle.back,Cradle.net,Cradle.drift,Cradle.row,three,center,
    burden,twice_crop,mul_sum,mask]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  ring

theorem third (d : ℝ) (H : Site L → X → ℂ) (T : Index L → Wave X) :
    (∑ x, Sumac.third H (center d x) (three T x)) =
      ∑ j, burden d j*thrice (crop d j.1 H) (T j) := by
  rw [←translate]
  simp only [Sumac.third,Sumac.slice,Cradle.back,Cradle.net,Cradle.drift,Cradle.row,
    three,center,burden,thrice_crop,mul_sum,mask]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv => rhs;rw [Skein.swap_sum]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ =>
    sum_congr rfl fun l _ => sum_congr rfl fun b _ => ?_
  ring

end Verbena
end Moat
