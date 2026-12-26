module

public import Moat.MintYoung
public import Moat.MintSigned

/-! # A one-sided comparison with the ideal endpoint diagonal
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mint
open Moat.Shear Moat.Chords Moat.PairLog
variable {L : ℕ} [NeZero L] {k l v q P ζ : Site L}
    {r w a σ t τ e δ α β R C D : ℝ}
    {E : Type} [NormedAddCommGroup E]
    {U V W : Site L → Site L → E} {F G : Site L → Site L → Site L → E}
    {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)

open Moat.Lime Moat.Anise
local notation "𝑴" => (PairLog.contact 1)

theorem expand (ht : 0 < τ) (σ : ℝ) (W V : Site L → Site L → E) :
    diagonal σ W ≤ diagonal σ V + τ*diagonal σ V + (1+1/τ)*diagonal σ (W-V) := by
  have hv := volume_pos L
  unfold diagonal
  rw [mul_left_comm τ,mul_left_comm (1+1/τ),←mul_add,←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [total,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun v _ => ?_
  dsimp only [Pi.sub_apply]
  rw [←mul_assoc τ,←mul_assoc (1+1/τ),←add_mul,←add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (prop_pos ..)
  have h : ‖W (k+l) v‖ ≤ ‖V (k+l) v‖ + ‖W (k+l) v - V (k+l) v‖ :=
    calc
      _ = ‖V (k+l) v + (W (k+l) v - V (k+l) v)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le ..
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by
    linarith only [scalar ht ‖V (k+l) v‖ ‖W (k+l) v - V (k+l) v‖])

theorem compare (ht : 0 < τ) (hb : 0 < β) (hl : 1 ≤ β*L) (hW : Near R β W)
    (hV : Near R β V) (σ : ℝ) :
    diagonal σ W ≤ diagonal σ V + τ*(32/β*𝑴 V) + (1+1/τ)*(32/β*𝑴 (W-V)) :=
  (expand ht σ W V).trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (height_le hb hl hV σ) ht.le))
    (mul_le_mul_of_nonneg_left (height_le hb hl (diff hW hV) σ) (by positivity)))

end Mint
end Moat
