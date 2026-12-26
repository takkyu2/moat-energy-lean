module

public import Moat.AniseResult
public import Moat.LimeRows

/-! # Changing either amplitude in a real exchange pairing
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
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V W : Site L → Site L → E} {F G : Site L → Site L → Site L → E}
    {m : Site L → Site L → ℝ}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)

open Moat.Lime Moat.Anise
local notation "𝑴" => (PairLog.contact 1)

theorem re_le (σ : ℝ) (W U : Site L → Site L → E) :
    Anise.signed σ W U ≤ exchange σ W U := by
  have hv := volume_pos L
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun v _ => ?_
  exact mul_le_mul_of_nonneg_right ((Complex.re_le_norm _).trans (norm_inner_le_norm ..))
    (prop_pos ..)

theorem change (σ : ℝ) (W U V Y : Site L → Site L → E) :
    Anise.signed σ W U ≤ Anise.signed σ V Y + exchange σ (W-V) U + exchange σ V (U-Y) := by
  have he : Anise.signed σ W U = Anise.signed σ V Y + Anise.signed σ (W-V) U + Anise.signed σ V (U-Y) := by
    unfold Anise.signed
    rw [←mul_add,←mul_add]
    congr 1
    simp only [total,←sum_add_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun v _ => ?_
    simp only [Pi.sub_apply,inner_sub_left,inner_sub_right,Complex.sub_re]
    ring
  exact he.trans_le (add_le_add (add_le_add le_rfl (re_le ..)) (re_le ..))

omit [InnerProductSpace ℂ E] in
theorem positive (U : Site L → Site L → E) : 0 ≤ 𝑴 U := by
  have hv := volume_pos L
  unfold contact
  positivity

omit [InnerProductSpace ℂ E] in
theorem homogeneous (a : ℝ) (U : Site L → Site L → E) :
    PairLog.contact a U = a*𝑴 U := by
  simp only [PairLog.contact,one_mul,←mul_sum]
  ring

end Mint
end Moat
