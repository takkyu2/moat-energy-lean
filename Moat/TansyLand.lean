module

public import Moat.BalsaUniform
public import Moat.OffsetEnd
public import Moat.Chord

/-! # Uniform translation modulus of a compact endpoint profile
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tansy
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Axial
variable {L : ℕ} [NeZero L] {n : ℕ} {I : Type} [Fintype I]
    {k p q P ζ j : Site L} {o i : Bool} {X Z : Finset (Site L)}
    {t d r C u v R w σ θ e : ℝ} {φ : Momentum → ℝ}
local notation "𝑱" => Bool × Label L
local notation "𝜇" => distribution X n
local notation "𝛥" => (2*(n:ℝ)*u)

open Contour LZ Tiles


theorem axis (j k : ZMod L) (hj : |actual j| ≤ 1) :
    |actual j-actual k| ≤ 12*stepDist j k := by
  have hh : |actual j-actual k| ≤ 3*π/2 := by
    linarith only [hj,actual_max k,abs_sub (actual j) (actual k),pi_gt_three]
  rw [← one_mul |actual j-actual k|]
  refine LZ.Mid.recover (step_nonneg j k) zero_le_one hh ?_ ?_
  · rw [one_mul,(actual_trig j).1,(actual_trig k).1]
    exact le_add_of_nonneg_right (abs_nonneg _)
  rw [one_mul,(actual_trig j).2,(actual_trig k).2]
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem near (hk : ‖land k‖ ≤ 1) (p : Site L) :
    ‖land k-land p‖ ≤ 12*gap k p := by
  have hx := axis k.1 p.1 ((dx_le (land k)).trans hk)
  have hy := axis k.2 p.2 ((dy_le (land k)).trans hk)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  change max |actual k.1-actual p.1| |actual k.2-actual p.2| ≤
    12*(stepDist k.1 p.1+stepDist k.2 p.2)
  apply max_le <;> linarith only [hx,hy,step_nonneg k.1 p.1,step_nonneg k.2 p.2]

omit [NeZero L] in
theorem location (hw : 0 < w) (hd : Offset.Tame C φ) (h : C*w ≤ 1)
    (hk : Offset.endpoint w φ k ≠ 0) : ‖land k‖ ≤ C*w ∧ ‖land k‖ ≤ 1 := by
  refine ⟨?_,le_trans ?_ h⟩ <;>
    rw [Offset.scaled hw,norm_smul,Real.norm_eq_abs,abs_of_pos hw,mul_comm] <;>
    exact mul_le_mul_of_nonneg_right (hd.support _ hk) hw.le

theorem distance (hw : 0 < w) (hd : Offset.Tame C φ) (h : C*w ≤ 1) (k p : Site L) :
    |Offset.endpoint w φ k-Offset.endpoint w φ p| ≤ C*(w⁻¹*(12*gap k p)) := by
  by_cases he : Offset.endpoint w φ k = 0 ∧ Offset.endpoint w φ p = 0
  · rw [he.1,he.2,sub_zero,abs_zero]
    have hc := zero_lt_one.trans_le hd.one
    have hg := gap_nonneg k p
    positivity
  have hb : ‖land k-land p‖ ≤ 12*gap k p := by
    by_cases hk : Offset.endpoint w φ k = 0
    · rw [norm_sub_rev,gap_comm]
      exact Tansy.near (location hw hd h (fun hp => he ⟨hk,hp⟩)).2 _
    exact Tansy.near (location hw hd h hk).2 _
  refine (hd.change _ _).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hd.one))
  rw [Offset.location,Offset.location,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem turn_zero (o i : Bool) (k : Site L) : gap (Balsa.spin L o i k) 0 = gap k 0 := by
  have ht := turn_gap o k 0
  rw [show turn o (0 : Site L) = 0 by cases o <;> rfl] at ht
  cases i
  · exact ht
  exact (Cloud.gap_neg (turn o k)).trans ht

end Tansy
end Moat
