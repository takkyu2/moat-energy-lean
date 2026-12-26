module

public import Moat.SkeinSplit

/-! # A physical upper bound for the kinetic dual cost with no loss on the diagonal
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

open Moat.Chords
variable {X J : Type} [Fintype X] [Fintype J] {H : Site L → X → ℂ}
    {F : Site L → Site L → Wave X} {V : Site L → Site L → Site L → Wave X}
    {A : Symbol L I} {C : Symbol L J} {U : Input L I (Wave X)} {T : Input L J (Wave X)}
    {r e D σ : ℝ}

def remainder (r e d B D : ℝ) (H : Site L → X → ℂ)
    (U : Input L I (Wave X)) (T : Input L J (Wave X)) :=
  2*r*e*(4^4*D*raw T)+(6*r^2/e)*
    (4^6*B*single d H U+4^6*D*single d H T+4^8*D*pair d H T)

theorem plain (hH : Cradle.Canon H r) (hr : 1 ≤ r)
    (hd : 0 < d) (he : 0 < e) (he' : e ≤ 1)
    (hA : Regular d B 6 A) (hC : Regular d D 8 C)
    (hf : build A U = pad F) (hv : build C T = bulk V) :
    (∑ k, ‖combined H F V k‖^2) ≤
      r*singleSum F + 2*r^2*tripleSum V + remainder r e d B D H U T := by
  rw [physical_sum]
  have h := apply_bound hH hr hd he he' hA hC U T
  simp only [field,outputCost,total,hf,hv,pad_price,bulk_price] at h
  rwa [remainder,←add_assoc]

def lossFactor (a : ℝ) := 1+34*4^8*a

theorem bill (hH : Cradle.Canon H r) (hr : 1 ≤ r) (ha : 0 ≤ a)
    (hd : 0 < d) (hl : Atlas.step L ≤ d) (he : 0 < e) (he' : e ≤ 1)
    (hA : Regular d B 6 A) (hC : Regular d D 8 C)
    (hf : build A U = pad F) {G : Site L → Site L → Site L → Wave X}
    (hv : build C T = bulk (PairLog.coefficient σ G)) :
    PairLog.expense a (combined H F (PairLog.coefficient σ G)) ≤
      r*directPrice a F + r^2*PairLog.weighted a σ G +
        lossFactor a*remainder r e d B D H U T := by
  have h₁ := plain hH hr hd he he' hA hC hf hv
  have h₂ := plain hH hr hd he he'
    ((hA.dispersive hd hl (first_path L)).mono
      (show 34*(4^6*B) ≤ 34*(4^8*B) by linarith only [hA.nonneg]))
    (hC.dispersive hd hl (last_path L)) (first_build hf) (last_build hv)
  rw [split,direct_price,triple_price]
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ ha)).trans_eq ?_
  unfold lossFactor remainder
  ring

end Skein
end Moat
