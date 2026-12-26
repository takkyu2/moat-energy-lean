module

public import Moat.MintRows

/-! # Row estimates in both directions under an endpoint restriction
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

def fee (β R : ℝ) (U : Site L → Site L → E) :=
  𝑐*total (fun k l v => ‖U (l+v) k‖^2*cost β R (k+l))

theorem fee_le (hb : 0 < β) (hR : 0 < R) (hu : R ≤ 1/2) (hl : 1 ≤ R*L)
    (U : Site L → Site L → E) : fee β R U ≤ 36*R^2/β^2*𝑴 U := by
  have h := volume_pos L
  rw [fee,←swapped,regroup,contact]
  simp only [one_mul]
  rw [←mul_assoc (36*R^2/β^2),show 36*R^2/β^2*(2/𝑉) = 𝑐*(36*R^2/β^2*𝑉) by field_simp, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [mul_sum]
  refine sum_le_sum fun v _ => sum_le_sum fun P _ => ?_
  simp only [sub_add_cancel,←mul_sum]
  exact (mul_le_mul_of_nonneg_left (disk hb hR hu hl P v)
    (sq_nonneg ‖U P v‖)).trans_eq (mul_comm ..)

theorem height_le (hb : 0 < β) (hl : 1 ≤ β*L) (hW : Near R β W) (σ : ℝ) :
    diagonal σ W ≤ 32/β*𝑴 W := by
  rw [Lime.diag]
  refine (bill_le (m:=fun _ _ => 32/β) (fun _ _ h => row hb hl (hW _ _ h).2 σ _)).trans_eq ?_
  simp only [bill,contact,one_mul,←mul_sum]
  ring

omit [NeZero L] in
theorem diff (hW : Near R β W) (hV : Near R β V) : Near R β (W-V) := by
  intro P v hh
  by_cases h : W P v = 0
  · exact hV _ _ fun he => hh (by simp [h,he])
  exact hW _ _ h

end Mint
end Moat
