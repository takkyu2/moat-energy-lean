module

public import Moat.ShellPositive

/-! # Absolute marginals of a repaired kernel
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace LogShell

open Moat.Weave Moat.Duet
variable {B N : ℕ} [NeZero B] {Q p q k : Site B} {A T : Kernel B}
    {f b : Site B → ℝ} {P H w x y t a d E : ℝ}

theorem total_absolute (ha : ∀ p q, 0 ≤ A p q) (Q q : Site B) :
    Moss.absolute (sweep Q A) q = 2*(row A q + col A q + tail Q A q) := by
  simp only [Moss.absolute,abs_of_nonneg (sweep_pos Q ha _ _)]
  exact marginal_sweep Q A q

theorem sum_absolute (ha : ∀ p q, 0 ≤ A p q) (Q : Site B) :
    ∑ q, Moss.absolute (sweep Q A) q = 6 * ∑ q, row A q := by
  simp only [total_absolute ha,←mul_sum,sum_add_distrib,col_total,sum_tail]
  ring

theorem abs_repair (ha : ∀ p q, 0 ≤ A p q) (hb : ∀ p, 0 ≤ b p)
    (hb' : ∑ p, b p = 1) (hs : ∑ p, row A p = t^3)
    (hm : ∀ p, b p ≤ a) (hr : ∀ p, row A p ≤ a*t^3)
    (hc : ∀ p, col A p ≤ a*t^3) (ht : ∀ p, tail Q A p ≤ a*t^3) :
    first (Moss.absolute (repair Q b A)) ≤ 144*(volume B*a)*t^6 := by
  let C := Weave.spread b A
  have hc' (p q) : 0 ≤ C p q := mul_nonneg (hb p) (col_pos ha q)
  have hs' : ∑ p, row C p = t^3 := by
    rw [←col_total]
    simp only [C,spread_col hb',col_total,hs]
  have ht' : 0 ≤ t^3 := hs ▸
    (show 0 ≤ ∑ p, row A p from sum_nonneg fun _ _ => sum_nonneg fun _ _ => ha _ _)
  let S := fun q => Moss.absolute (sweep Q A) q + Moss.absolute (sweep Q C) q
  have h₁ (q) : Moss.absolute (repair Q b A) q ≤ S q := by
    unfold S
    simp only [Moss.absolute,repair,corrected,Weave.sub,Pi.sub_apply,←sum_add_distrib,C]
    exact sum_le_sum fun p _ => abs_sub ..
  have h₂ (q) : S q ≤ 12*(a*t^3) := by
    have h₃ : tail Q C q ≤ a*t^3 := (tail_spread Q ha hm q).trans_eq (by rw [hs])
    have h₄ : row C q ≤ a*t^3 := by
      rw [show C = Weave.spread b A from rfl,spread_row,hs]
      exact mul_le_mul_of_nonneg_right (hm q) ht'
    have h₅ : col C q ≤ a*t^3 := by rw [show C = Weave.spread b A from rfl,spread_col hb'];exact hc q
    unfold S
    rw [total_absolute ha,total_absolute hc']
    linarith only [hr q,hc q,ht q,h₃,h₄,h₅]
  have hh (q) : Moss.absolute (repair Q b A) q ^ 2 ≤ S q * (12*(a*t^3)) := by
    rw [sq]
    have hp : 0 ≤ Moss.absolute (repair Q b A) q := sum_nonneg fun _ _ => abs_nonneg _
    exact mul_le_mul (h₁ q) ((h₁ q).trans (h₂ q)) hp (hp.trans (h₁ q))
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => hh q) (volume_pos B).le).trans_eq ?_
  rw [←sum_mul]
  simp only [S,sum_add_distrib,sum_absolute ha,sum_absolute hc',hs,hs']
  ring

end LogShell
end Moat
