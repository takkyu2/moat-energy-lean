module

public import Moat.BambooEmit
public import Moat.FringeCut

/-! # Plancherel for the response and comparison of two test fields
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Seaweed
open Moat.Crush Moat.Truncated
variable {L N M : ℕ} [NeZero L] {u : Repulsion} {ψ φ : Wave (Site L)}
    {a b μ : ℝ} {j : Occ (Site L)} {x : Site L}
local notation "𝑲" => Site L
local notation "𝑿" => Wave (Site L)
local notation "𝑽" => volume L
open Moat.Mirror Moat.Aegis
variable {I : Type} [Fintype I] [Nonempty I] {r A B E : ℝ}
    {F : Finset (Site L)} {D : Site L → Wave (Site L)}
local notation "𝒀" => Wave (Space I 𝑲)
variable {W : Site L → Wave (Space I (Site L))}
local notation "𝔅" => (∑ x, ‖D x‖^2)
local notation "𝔇" => (fun x => record I r (D x))
local notation "𝑯₀" => main I r (∅ : Finset 𝑲)
local notation "𝑹" => record I r
open Moat.Nettle Moat.Chords
variable {Z U : Site L → Wave (Space I (Site L))} {S : Finset (Site L)} {G H R T : ℝ}
set_option maxHeartbeats 700000
omit [Nonempty I] [Fintype I] in
theorem pl (F : Finset 𝑲) (W : 𝑲 → 𝒀) :
    ∑ x, ‖response F W x‖^2 ≤ ∑ k, ‖(g (momentum k):ℂ) • W k‖^2 := by
  change (∑ x, ‖synth (fun k => ((g (momentum k)*Aegis.high F k:ℝ):ℂ) • W k) x‖^2) ≤ _
  rw [synth_parseval]
  refine sum_le_sum fun k _ => ?_
  by_cases hk : k ∈ F
  · simp [Aegis.high,hk]
  simp [Aegis.high,hk]

omit [Nonempty I] [Fintype I] in
theorem difference (F : Finset 𝑲) (U W : 𝑲 → 𝒀) :
    response F U-response F W = response F (U-W) := by
  funext x
  simp only [Pi.sub_apply,response,smul_sub,sum_sub_distrib]

omit [Nonempty I] [Fintype I] in
theorem energy (ha : 0 ≤ a) (hw : PairLog.expense a W ≤ E) (F : Finset 𝑲) :
    ∑ x, ‖response F W x‖^2 ≤ 9*E := by
  refine (pl F W).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hw (by norm_num)))
  rw [PairLog.expense,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,←mul_assoc]
  have hh : height k ^ 2 ≤ 9 := by
    exact (pow_le_pow_left₀ (height_nonneg _) (Fringe.below k) 2).trans_eq (by norm_num)
  exact mul_le_mul_of_nonneg_right (hh.trans (le_mul_of_one_le_right (by norm_num)
    (le_add_of_nonneg_right (by positivity)))) (sq_nonneg _)

omit [Nonempty I] [Fintype I] in
theorem together (h : ∑ x, ‖W x-U x‖^2 ≤ H) (ht : ∑ x, ‖U x-Z x‖^2 ≤ T) :
    ∑ x, ‖W x-Z x‖^2 ≤ 2*H+2*T := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h zero_le_two)
    (mul_le_mul_of_nonneg_left ht zero_le_two))
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simpa only [sub_add_sub_cancel] using Skein.add_le (W x-U x) (U x-Z x)

omit [Nonempty I] [Fintype I] in
theorem mass (ha : 0 ≤ a) (hw : PairLog.expense a W ≤ E)
    (hd : ∑ x, ‖response F W x-Z x‖^2 ≤ T) :
    ∑ x, ‖Z x‖^2 ≤ 2*T+18*E := by
  rw [show (18:ℝ) = 2*9 by norm_num,mul_assoc]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hd zero_le_two)
    (mul_le_mul_of_nonneg_left (energy ha hw F) zero_le_two))
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [norm_sub_rev]
  simpa only [sub_add_cancel] using Skein.add_le (Z x-response F W x) (response F W x)

end Seaweed
end Moat
