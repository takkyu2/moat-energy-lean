module

public import Moat.VerbenaSplit
public import Moat.VerbenaReflect
public import Moat.VerbenaPlain

/-! # Joint price with the physical multiplicities one, two and six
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

variable {X : Type} [Fintype X] {H : Site L → X → ℂ}
    {F : Site L → Site L → Wave X} {V : Site L → Site L → Site L → Wave X}
    {T : Site L → Site L → Site L → Site L → Wave X} {r e : ℝ}

open Moat.Skein (pad singleSum tripleSum raw single pair combined)
open Moat.Ginkgo (cubic)
variable {J K : Type} [Fintype J] [Fintype K]
    {A : Skein.Symbol L I} {C : Skein.Symbol L J} {G : Symbol L K}
    {U : Input L I (Wave X)} {R : Input L J (Wave X)} {Q : Input L K (Wave X)}
    {D M σ : ℝ}
set_option maxHeartbeats 1100000

open Moat.Skein (shiftF shiftV directPrice)
open Moat.Ginkgo (coeff weightedSum)
open Moat.Chords


def lossFactor (a : ℝ) := 1+34*4^12*a

theorem bill (hH : Cradle.Canon H r) (hr : 1 ≤ r) (hr' : r ≤ 2) (ha : 0 ≤ a)
    (hd : 0 < d) (hl : Atlas.step L ≤ d) (he : 0 < e) (he' : e ≤ 1)
    (hA : Skein.Regular d B 6 A) (hC : Skein.Regular d D 8 C) (hG : Regular d M 12 G)
    (hf : Skein.build A U = pad F) {Y : Site L → Site L → Site L → Wave X}
    (hv : Skein.build C R = Skein.bulk (PairLog.coefficient σ Y))
    (ht : build G Q = bulk (coeff σ T)) (hs : ∀ k p q l, T k p q l = T k p l q) :
    PairLog.expense a (combined H F (PairLog.coefficient σ Y) - cubic H (coeff σ T)) ≤
      r*directPrice a F + r^2*PairLog.weighted a σ Y + r^3*weightedSum a σ T +
        lossFactor a*remainder e d B D M H U R Q := by
  have hn := hG.scale (c:=-1) (by simp)
  have hh : ∀ k p q l, (-coeff σ T) k p q l = (-coeff σ T) k p l q :=
    fun k p q l => congrArg Neg.neg (coeff_swap hs σ k p q l)
  have h₁ := plain hH hr hr' hd he he' hA hC hn hf hv (reflected ht) hh
  have h₂ := plain hH hr hr' hd he he'
    ((hA.dispersive hd hl (Skein.first_path L)).mono
      (show 34*(4^6*B) ≤ 34*(4^12*B) by linarith only [hA.nonneg]))
    ((hC.dispersive hd hl (Skein.last_path L)).mono
      (show 34*(4^8*D) ≤ 34*(4^12*D) by linarith only [hC.nonneg]))
    (hn.dispersive hd hl (last_path L)) (Skein.first_build hf) (Skein.last_build hv)
    (last_build (reflected ht)) (fun k p q l => by rw [shiftT,shiftT,hh])
  rw [negative,split,Skein.direct_price,Skein.triple_price,four_price]
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ ha)).trans_eq ?_
  unfold lossFactor remainder
  ring

end Verbena
end Moat
