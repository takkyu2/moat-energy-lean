module

public import Moat.VerbenaPosition

/-! # Translate the joint normal-ordering bound to Fourier variables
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


def physical (H : Site L → X → ℂ) (W V : Skein.Index L → Wave X)
    (T : Index L → Wave X) (x : Site L) :=
  Sumac.build H (one W x) (two V x) (three T x)

def fee (d : ℝ) (T : Index L → Wave X) := ∑ j, burden d j*‖T j‖^2

def singleCost (d : ℝ) (H : Site L → X → ℂ) (T : Index L → Wave X) :=
  ∑ j, burden d j*localMass (crop d j.1 H) (T j)
def pairCost (d : ℝ) (H : Site L → X → ℂ) (T : Index L → Wave X) :=
  ∑ j, burden d j*Guard.twice (crop d j.1 H) (T j)
def threeCost (d : ℝ) (H : Site L → X → ℂ) (T : Index L → Wave X) :=
  ∑ j, burden d j*thrice (crop d j.1 H) (T j)

theorem normal (hH : Cradle.Canon H r) (hr : 1 ≤ r) (hr' : r ≤ 2) (hd : 0 < d)
    (he : 0 < e) (he' : e ≤ 1) (W V : Skein.Index L → Wave X)
    (hT : ∀ x, Sumac.Sym (three T x)) :
    (∑ x, ‖physical H W V T x‖^2) ≤
      r*Skein.total W + 2*r^2*Skein.total V + 6*r^3*(∑ j, ‖T j‖^2) +
      (128*e*(Skein.fee d V+fee d T)+(512/e)*
        (Skein.firstCost d H W + Skein.firstCost d H V + Skein.pairCost d H V +
         singleCost d H T + pairCost d H T + threeCost d H T)) := by
  have hp := zero_lt_one.trans_le hr
  have h := sum_le_sum (s:=univ) fun x _ => Sumac.normal (f:=one W x) (V:=two V x)
    hH hr hr' (w:=center d x) (fun _ => weight_min hd _) he he' (hT x)
  simp only [sum_add_distrib,←mul_sum,Skein.front,Skein.two_mass,Skein.mid,Skein.back,
    surface,three_mass,first,second,third] at h
  exact h.trans (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (Skein.one_mass W) hp.le) le_rfl) le_rfl)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (add_le_add (add_le_add (add_le_add (Skein.ones hd H W) le_rfl)
          le_rfl) le_rfl) le_rfl) le_rfl) (by positivity))))

end Verbena
end Moat
