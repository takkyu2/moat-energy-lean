module

public import Moat.StemSignal
public import Moat.AegisPhysical

/-! # Kinetic estimate for one smooth creation against an arbitrary list of tests
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Grove

open Moat.Skein Moat.Chords Moat.Mirror Moat.Spectral
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
  {a b d t r B C D σ α R e : ℝ} {ψ : Wave (Site L)} {S : Finset (Site L)}
  {P k p q : Site L} {V : J → Mirror.Test I L}
  {A : Symbol L J} {F : Site L → Site L → Wave (Space I (Site L))}
  {U : Input L J (Wave (Space I (Site L)))}
local notation "𝑉" => volume L

theorem zero_regular (d : ℝ) (n : ℕ) : Regular d 0 n (0 : Symbol L Unit) := by
  induction n with
  | zero => simp [Regular,Quota]
  | succ n ih =>
    rw [Regular]
    refine ⟨ih,fun v _ => ?_⟩
    rw [show Skein.delta d v (0 : Symbol L Unit) = 0 by funext x i;simp [Skein.delta]]
    exact ih


theorem direct_plain {X : Type} [Fintype X] {H : Site L → X → ℂ}
    {U : Input L J (Wave X)} {F : Site L → Site L → Wave X}
    (hH : Cradle.Canon H r) (hr : 1 ≤ r) (hd : 0 < d)
    (hA : Regular d B 6 A) (hf : build A U = pad F) :
    (∑ k, ‖combined H F 0 k‖^2) ≤
      r*singleSum F + 6*r^2*(4^6*B*single d H U) := by
  have hz : build (0 : Symbol L Unit) (0 : Input L Unit (Wave X)) =
      bulk (0 : Site L → Site L → Site L → Wave X) := by funext w;simp [build,bulk]
  have hh := Skein.plain (I:=J) (J:=Unit) (L:=L) (X:=X) (A:=A) (B:=B) (C:=0) (D:=0)
    (U:=U) (F:=F) (V:=0) (T:=0) (e:=1) hH hr hd one_pos le_rfl hA (zero_regular (L:=L) d 8) hf hz
  simp only [Skein.remainder,tripleSum,Pi.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),
    sum_const_zero,mul_zero,zero_mul,add_zero,zero_add,div_one] at hh
  exact hh

theorem mass {X : Type} [Fintype X] {U : Input L J (Wave X)}
    {F : Site L → Site L → Wave X}
    (hA : Regular d B 6 A) (hf : build A U = pad F) :
    singleSum F ≤ B*raw U := by
  rw [←pad_price,←hf,←Skein.isometry]
  exact Skein.estimate hA.toQuota U

omit [Nonempty I] in
theorem one_cost (hr : 1 < r) (hd : 0 < d)
    (hA : Regular d B 6 A) (hf : build A U = pad F) (S : Finset (Site L)) :
    (∑ k, ‖combined (Aegis.main I r S) F 0 k‖^2) ≤
      r*(B*raw U) + 6*r^2*(4^6*B*single d (Aegis.main I r S) U) := by
  have hh := direct_plain (Aegis.main_gram I hr S) hr.le hd hA hf
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (mass hA hf)
    (zero_le_one.trans hr.le)) le_rfl)

theorem one (hr : 1 < r) (hd : 0 < d)
    (hA : Regular d B 6 A) (hf : build A U = pad F)
    (hF : ∀ k p, F k p ≠ 0 → p ∉ S) (ψ : Wave (Site L)) :
    |Skein.direct r F ψ| ≤
      √(r*(B*raw U) + 6*r^2*(4^6*B*single d (Aegis.main I r S) U))*√(Moat.kinetic ψ) := by
  have h := Skein.kinetic le_rfl hr one_pos hF (D:=0) (by simp [Off]) (by simp) ψ
  rw [Truncated.at_zero] at h
  have hh : PairLog.coefficient 1 (0 : Site L → Site L → Site L → Wave (Space I (Site L))) = 0 := by
    funext k p q
    simp [PairLog.coefficient,PairLog.triple]
  rw [hh,show three (I:=I) r 0 ψ = 0 by simp [three,PairLog.pairing,PairLog.total],
    add_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_right (sqrt_le_sqrt ?_) (sqrt_nonneg _))
  simpa only [PairLog.expense,zero_mul,add_zero,one_mul] using one_cost hr hd hA hf S

end Grove
end Moat
