module

public import Moat.PairLogTruncated

/-! # A separate diagonal and exchange majorant for the cyclic charge
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Lime
open Moat.Chords Moat.PairLog
variable {L : ℕ} [NeZero L] {k l v q P : Site L}
    {r w a σ t τ e δ α B D : ℝ}
    {E : Type*} [NormedAddCommGroup E]
    {U V : Site L → Site L → E} {F : Site L → Site L → Site L → E}
local notation "𝑉" => volume L
local notation "𝑐" => (2/𝑉^2)

def diagonal (σ : ℝ) (U : Site L → Site L → E) :=
  𝑐*total (fun k l v => ‖U (k+l) v‖^2*propagator σ k l v)

def exchange (σ : ℝ) (U V : Site L → Site L → E) :=
  𝑐*total (fun k l v => ‖U (k+l) v‖*‖V (l+v) k‖*propagator σ k l v)

def levy (σ w : ℝ) (U : Site L → Site L → E) :=
  𝑐*total (fun k l v => tax w v*Track.weight w k*‖U (k+l) v‖^2*propagator σ k l v)

omit [NeZero L] in
theorem prop_pos (σ : ℝ) (k l v : Site L) : 0 ≤ propagator σ k l v := by
  unfold propagator sumSq
  positivity

theorem swapped (f : Site L → Site L → Site L → ℝ) :
    total (fun k l v => f v l k) = total f := by
  have h := rotate_three (fun k l v => f v k l)
  have h₁ : total (fun k l v => f v l k) = total (fun k l v => f v k l) := by
    rw [←rotate_three,←rotate_three (fun k l v => f v k l)]
    unfold total
    exact sum_congr rfl fun _ _ => sum_comm
  exact h₁.trans h.symm

theorem swap (σ : ℝ) (U V : Site L → Site L → E) :
    exchange σ U V = exchange σ V U := by
  rw [exchange,exchange,←swapped]
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun v _ => ?_
  simp only [add_comm v l,add_comm l k,mul_comm ‖U _ _‖,propagator,sumSq]
  ring_nf

omit [NeZero L] in
theorem triangle (x y z : E) (a b c : ℝ)
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) (hz : ‖z‖ ≤ c) (hd : 0 ≤ D) :
    ‖x+y+z‖^2*D ≤ (a^2*D+2*(a*b*D))+(b^2*D+2*(b*c*D))+(c^2*D+2*(c*a*D)) := by
  have he := (norm_add_le (x+y) z).trans (add_le_add ((norm_add_le x y).trans (add_le_add hx hy)) hz)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) he 2) hd).trans_eq (by ring)

theorem major (σ : ℝ) (h : ∀ k l v, ‖F k l v‖ ≤ ‖U (k+l) v‖) :
    amount σ F ≤ diagonal σ U+2*exchange σ U U := by
  let G := fun k l v : Site L => ‖U (k+l) v‖^2*propagator σ k l v+
    2*(‖U (k+l) v‖*‖U (l+v) k‖*propagator σ k l v)
  have hh : total (fun k l v => ‖triple F k l v‖^2*propagator σ k l v) ≤ 3*total G := by
    refine le_trans (b:=total fun k l v => G k l v+G l v k+G v k l) ?_ ?_
    · refine sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun v _ => ?_
      dsimp only [G,triple]
      rw [prop_rotate σ l v k,prop_rotate σ k l v]
      exact triangle _ _ _ _ _ _ (h k l v) (h l v k) (h v k l) (prop_pos ..)
    have h₁ := rotate_three G
    have h₂ := rotate_three fun k l v => G l v k
    simp only [total,sum_add_distrib] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  have hv := volume_pos L
  unfold amount
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  simp only [G,total,sum_add_distrib,←mul_sum,diagonal,exchange]
  ring

theorem weighted [InnerProductSpace ℂ E] (hσ : 0 < σ) (ha : 0 ≤ a)
    (h : ∀ k l v, ‖F k l v‖ ≤ ‖U (k+l) v‖) :
    PairLog.weighted a σ F ≤ diagonal σ U+2*exchange σ U U+contact (3*a) U :=
  (PairLog.excess hσ ha h).trans (add_le_add
    ((coefficient_cost hσ F).trans (major σ h)) le_rfl)

end Lime
end Moat
