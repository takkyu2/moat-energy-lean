module

public import Moat.PairLogRates

/-! # A discrete logarithmic moment from a linear sublevel count
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Orchard

variable {I : Type} {S : Finset I} {x y g : I → ℝ} {C p q a b : ℝ}


def under (S : Finset I) (x : I → ℝ) (p : ℝ) := S.filter (fun i => x i ≤ p)

theorem step (hp : 0 < p) (hx : ∀ i ∈ S, 0 < x i) :
    ∑ i ∈ under S x p, log (p/x i) ≤
      ((under S x p).card:ℝ) + ∑ i ∈ under S x (p/2), log (p/2/x i) := by
  have hv : under (under S x p) x (p/2) = under S x (p/2) := by
    ext i
    simp only [under,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (by linarith)⟩,h.2⟩⟩
  have h₁ : ((under S x p).card:ℝ) = ∑ _ ∈ under S x p, (1:ℝ) := by simp
  rw [h₁,←hv]
  unfold under
  conv_rhs => arg 2; rw [sum_filter]
  rw [←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have he := hx i (mem_filter.mp hi).1
  have h₂ := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  split
  · rw [show p/x i = 2*(p/2/x i) by ring,log_mul (by norm_num) (by positivity)]
    linarith only [h₂]
  next hn =>
    have ha := log_le_log (show 0 < p/x i by positivity)
      ((div_le_iff₀ he).mpr (by linarith only [hn]) : p/x i ≤ 2)
    linarith only [h₂,ha]

theorem moment (ha : 0 < a) (hx : ∀ i ∈ S, a ≤ x i) (hc : 0 ≤ C)
    (h : ∀ p, 0 < p → ((under S x p).card:ℝ) ≤ C*p) (hp : 0 < p) :
    ∑ i ∈ under S x p, log (p/x i) ≤ 2*C*p := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (p/a) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ ha] at hn
  induction n generalizing p with
  | zero =>
    rw [pow_zero,one_mul] at hn
    have he : under S x p = ∅ := eq_empty_of_forall_notMem fun i hi =>
      not_lt_of_ge ((hx i (mem_filter.mp hi).1).trans (mem_filter.mp hi).2) hn
    rw [he,sum_empty]
    positivity
  | succ n ih =>
    rw [pow_succ',mul_assoc] at hn
    refine (step hp (fun i hi => ha.trans_le (hx i hi))).trans ?_
    exact (add_le_add (h p hp) (ih (p:=p/2) (by positivity)
      (by linarith only [hn]))).trans_eq (by ring)

end Orchard
end Moat
