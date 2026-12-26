module

public import Moat.CactusColumn
public import Moat.CactusThin
public import Moat.FourLegYoung
public import Moat.LimeRows

/-! # Sharp diagonal charge in terms of the unweighted source
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cactus
open Moat.Chords Moat.Skein
variable {L : ℕ} [NeZero L] {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x k p q P v : Site L} {r s t σ ε a B : ℝ}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
set_option maxHeartbeats 750000


variable {m : Site L → Site L → ℝ} {U : Site L → Site L → E}
local notation "𝑮" => Flux.outgoing m U
local notation "𝑪" => shiftV (PairLog.coefficient σ 𝑮)
def factor (ε s : ℝ) := 1+ε+(1+1/ε)*(32*s)

theorem result {U : 𝑲 → 𝑲 → Wave X} (hσ : 0 < σ) (he : 0 < ε)
    (hs : ∀ k p, m k p = m p k) (hm : ∀ k p, |m k p| ≤ 1)
    (ht : 0 < s) (hL : 1 ≤ s*L) (h : ∀ P k, U P k ≠ 0 → height k ≤ s) :
    Yarrow.tracesCost (render (bulk (shiftV (PairLog.coefficient σ (Flux.outgoing m U))))) ≤
      factor ε s / 2 * Lime.bill (fun _ _ => 1) U := by
  have hv := volume_pos L
  have hh (v P : 𝑲) :
      4*‖column (shiftV (PairLog.coefficient σ (Flux.outgoing m U))) P v‖^2 ≤
      (1+ε)*‖U P v‖^2 + (1+1/ε)*((2/𝑽)^2*(8*s*𝑽)) *
        ∑ k, ‖U (P-k+v) k‖^2 := by
    have hb := half (U:=U) hσ hs hm P v
    rw [show (4:ℝ) = 2^2 by norm_num,←mul_pow]
    refine (pow_le_pow_left₀ (by positivity) hb 2).trans ((FourLeg.young he ..).trans ?_)
    rw [stray,mul_pow,mul_assoc,mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (thin ht hL h P v) (by positivity)) (by positivity))
  have hq := sum_le_sum (s:=univ) fun v _ => sum_le_sum (s:=univ) fun P _ => hh v P
  simp only [sum_add_distrib,←mul_sum,translate] at hq
  rw [measured _ (even hs)]
  simp only [Lime.bill,one_mul]
  rw [div_mul_eq_mul_div,div_le_iff₀ hv]
  exact hq.trans_eq (by unfold factor;field_simp;ring)

end Cactus
end Moat
