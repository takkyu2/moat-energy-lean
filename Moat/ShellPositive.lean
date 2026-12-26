module

public import Moat.ShellOrthogonal

/-! # A signed correction with a nonpositive kinetic cross term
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

variable {C : Kernel B} {v : Site B → ℝ}

omit [NeZero B] in
theorem sweep_pos (Q : Site B) (ha : ∀ p k, 0 ≤ A p k) (p k : Site B) :
    0 ≤ sweep Q A p k := by
  simp only [sweep]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (ha ..) (ha ..))
    (ha ..)) (ha ..)) (ha ..)) (ha ..)

theorem negative_cross (Q : Site B) (ha : ∀ p k, 0 ≤ A p k)
    (hc : ∀ p k, 0 ≤ C p k) (hv : ∀ p, 0 ≤ v p) :
    pay Q v (corrected Q A C) ≤ pay Q v (sweep Q A) + pay Q v (sweep Q C) := by
  rw [corrected,Weave.sub]
  simp only [pay,Pi.sub_apply,←sum_add_distrib,←mul_add]
  refine sum_le_sum fun q _ => sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hv _)
  linarith only [mul_nonneg (sweep_pos Q ha p q) (sweep_pos Q hc p q)]

theorem repair_cost (hd : Separated Q A) (ha : ∀ p k, 0 ≤ A p k) (hb : ∀ p, 0 ≤ b p) :
    Weave.charge Q (repair Q b A) ≤ budget Q A + 6*budget Q (Weave.spread b A) := by
  have hc (p k) : 0 ≤ Weave.spread b A p k := mul_nonneg (hb p) (col_pos ha k)
  have he := mul_le_mul_of_nonneg_left (negative_cross Q ha hc
    (v:=Weave.dispersion) (fun p => sq_nonneg _)) (sq_nonneg (volume B))
  refine le_trans ?_ (add_le_add hd.exact.le (charge_le Q (Weave.spread b A)))
  rw [repair,charge_eq,charge_eq,charge_eq]
  linarith only [he]

theorem repair_expense {m : ℝ}
    (ht : 0 ≤ t) (hf : ∀ p, 0 ≤ f p) (hs : ∑ p, f p = t^2)
    (hb : ∀ p, 0 ≤ b p) (hb' : ∑ p, b p = 1) (hm : ∀ p, b p ≤ m)
    (hw : ∀ k, 0 ≤ v k)
    (hc : ∀ p k, b p ≠ 0 → col (assign t f A) k ≠ 0 → toll Q Weave.dispersion p k ≤ v k)
    (he : ∀ p, f p ≠ 0 → moment v (A p) ≤ H)
    (hd : Separated Q (assign t f A)) (ha : ∀ p k, 0 ≤ A p k) :
    joint Q N f (Weave.kernel Q t b f A) ≤
      volume B * (∑ p, (N * Weave.dispersion p + t^2 * Weave.rate Q p A) * f p^2) +
        6*(volume B*m*(t^6*H)) := by
  have hm' := (hb 0).trans (hm 0)
  have he' := (spread_cost hb hb' hm hw hc).trans
    (mul_le_mul_of_nonneg_left (col_moment hw ht hf hs he) (mul_nonneg (volume_pos _).le hm'))
  refine (add_le_add le_rfl (repair_cost hd (assign_nonneg ht hf ha) hb)).trans ?_
  rw [←add_assoc]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left he' (by norm_num))
  rw [assign_cost,first]
  simp only [push,Weave.dispersion,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring

end LogShell
end Moat
