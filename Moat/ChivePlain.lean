module

public import Moat.ChiveTwoMoments
public import Moat.ChiveThreeMoments
public import Moat.VerbenaPlain

/-! # The plain estimate with operator bounds in each momentum fiber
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

theorem wide_plain (hH : Cradle.Canon H r) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hd : 0 < d) (he : 0 < e) (he' : e ≤ 1)
    (hA : Skein.Wide d B 6 A) (hC : Skein.Wide d D 8 C) (hG : Wide d M 12 G)
    (hf : Skein.build A U = pad F) (hv : Skein.build C R = Skein.bulk V)
    (ht : build G Q = bulk T) (hs : ∀ k p q l, T k p q l = T k p l q) :
    (∑ k, ‖joint H F V T k‖^2) ≤
      r*singleSum F + 2*r^2*tripleSum V + 6*r^3*fourSum T + remainder e d B D M H U R Q := by
  have hst : ∀ x, Sumac.Sym (three (field G Q) x) := by
    rw [field,ht]
    exact symmetric hs
  have h := normal hH hr hr' hd he he' (Skein.field A U) (Skein.field C R) hst
  have h₁ : Skein.total (Skein.field A U) = singleSum F := by
    rw [Skein.field,hf,Skein.total,Skein.isometry,Skein.pad_price]
  have h₂ : Skein.total (Skein.field C R) = tripleSum V := by
    rw [Skein.field,hv,Skein.total,Skein.isometry,Skein.bulk_price]
  have h₃ : (∑ j, ‖field G Q j‖^2) = fourSum T := by
    rw [field,ht,isometry,bulk_price]
  rw [h₁,h₂,h₃] at h
  rw [physical_sum,←hf,←hv,←ht]
  refine h.trans (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (Skein.wide_charge_zero hd hC.down.down.down.down R)
      (wide_charge_zero hd hG.down.down.down.down.down.down Q)) (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))))
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (Skein.wide_weighted_mass hd hA U H) (Skein.wide_weighted_mass hd hC.down.down R H))
    (Skein.wide_weighted_twice hd hC R H)) (wide_weighted_mass hd hG.down.down.down.down Q H))
    (wide_weighted_twice hd hG.down.down Q H)) (wide_weighted_thrice hd hG Q H)

end Verbena
end Moat
