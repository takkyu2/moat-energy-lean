module

public import Moat.CactusExchange

/-! # A unit coefficient on the unexchanged leg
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
def stray (U : 𝑲 → 𝑲 → E) (P v : 𝑲) := 2/𝑽 * ∑ k, ‖U (P-k+v) k‖

theorem half (hσ : 0 < σ) (hs : ∀ k p, m k p = m p k) (hm : ∀ k p, |m k p| ≤ 1)
    (P v : 𝑲) : 2*‖column 𝑪 P v‖ ≤ ‖U P v‖ + stray U P v := by
  have hv := volume_pos L
  have ha : ∑ k, 𝑪 (P-k) k v = column 𝑪 P v := by
    simpa only [show ∀ k : 𝑲, Equiv.subLeft P k = P-k from fun _ => rfl,sub_sub_cancel,
      column] using (Equiv.sum_comp (Equiv.subLeft P) (fun k => 𝑪 k (P-k) v))
  have hb : ∑ k, ‖U (v+k) (P-k)‖ = ∑ k, ‖U (P-k+v) k‖ := by
    simpa only [show ∀ k : 𝑲, Equiv.subLeft P k = P-k from fun _ => rfl,sub_sub_cancel,
      add_comm v] using (Equiv.sum_comp (Equiv.subLeft P) (fun k => ‖U (P-k+v) k‖))
  rw [←show ‖column 𝑪 P v + column 𝑪 P v‖ = 2*‖column 𝑪 P v‖ by
    rw [←two_smul ℂ,norm_smul,Complex.norm_ofNat]]
  conv => lhs;arg 1;rhs;rw [←ha]
  rw [column,←sum_add_distrib]
  refine (norm_sum_le ..).trans (le_trans (b:=∑ k, 𝑽⁻¹ *
    (‖U P v‖ + ‖U (P-k+v) k‖ + ‖U (v+k) (P-k)‖)) ?_ ?_)
  · refine sum_le_sum fun k _ => (together (U:=U) hσ hs k (P-k) v).trans ?_
    gcongr
    rw [PairLog.triple]
    refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
      (add_le_add ?_ (Flux.contract hm U ..))) (Flux.contract hm U ..))
    simpa only [add_sub_cancel] using Flux.contract hm U k (P-k) v
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,hb,sum_const,nsmul_eq_mul,card_univ,card_site,
    Nat.cast_pow,stray]
  change 𝑽⁻¹ * (𝑽 * ‖U P v‖ + _ + _) ≤ _
  rw [mul_add,mul_add,inv_mul_cancel_left₀ hv.ne']
  generalize (∑ k, ‖U (P-k+v) k‖) = z
  exact le_of_eq (by ring)

end Cactus
end Moat
