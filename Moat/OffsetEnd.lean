module

public import Moat.OffsetWidth
public import Moat.OffsetDistance

/-! # Profile supports at the carrier are separated from the retained tube and the zero denominator
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Offset

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step radial
variable {u : ℝ × ℝ} {q k : Momentum} {a b c d r m : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

variable {j i P : Site L} {D v : Momentum} {U : Momentum × ℝ × ℝ}
variable {W : Site L → Site L → ℝ}

variable {d : Momentum → ℝ}

variable {l k p : Site L} {C t₀ δ τ : ℝ}
local notation "𝑺" => Duet.tip L

def endpoint (w : ℝ) (d : Momentum → ℝ) (j : Site L) := d (location w j)
def high (w C : ℝ) (j : Site L) := if j ∈ Track.ball 0 (4*C*w) then (1:ℝ) else 0

theorem high_pos (w C : ℝ) (j : Site L) : 0 ≤ high w C j := by
  unfold high; split <;> norm_num

theorem high_sum (h : Scale x L α B w) (hc : 1 ≤ C) :
    ∑ j : Site L, high w C j ≤ 2304*C^2*w^2*𝑽 := by
  have hw := h.width
  have hp : 0 < C := zero_lt_one.trans_le hc
  have hm : 1 ≤ 4*C*w*L := by
    rw [mul_assoc _ w]
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hc]) (enough h)
  unfold high
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  exact (Track.ball_count _ (by positivity : 0 < 4*C*w) hm).trans_eq (by ring)

theorem high_one (h : Scale x L α B w) (hd : Tame C d) (hj : endpoint w d j ≠ 0) :
    high w C j = 1 := by
  have hh := hd.support _ hj
  apply ite_eq_left
  refine mem_filter.mpr ⟨mem_univ _,(gap_land j).trans ?_⟩
  rw [scaled h.width j,norm_smul,Real.norm_eq_abs,abs_of_pos h.width,mul_comm w,
    ←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) h.width.le

omit [NeZero L] in
theorem end_near (h : Scale x L α B w) (hd : Tame (1/x) d) (hj : endpoint w d j ≠ 0) :
    ‖land j‖ ≤ x^799 := by
  have hx := h.pos
  have hh := hd.support _ hj
  rw [scaled h.width j,norm_smul,Real.norm_eq_abs,abs_of_pos h.width]
  exact (mul_le_mul h.high hh (norm_nonneg _) (pow_nonneg hx.le _)).trans_eq (by field_simp)

omit [NeZero L] in
theorem end_local (h : Scale x L α B w) (hd : Tame (1/x) d) (hj : endpoint w d j ≠ 0) :
    closeToTip x w j :=
  (hd.support _ hj).trans (one_div_le_one_div_of_le (pow_pos h.pos 7)
    (by simpa using h.mono (i:=1) (j:=7)))

theorem end_disjoint (hL : 4 ∣ L) (h : Scale x L α B w)
    (hd : Tame (1/x) d) (hj : endpoint w d j ≠ 0) :
    ¬Far α B w (𝑺+j) := by
  intro hp
  have hu := hp.1 false
  rw [jac_rep (carrier_rep hL j),show (Q+land j).2=(land j).2 by simp [Q]] at hu
  have he : α ≤ ‖land j‖ := hu.trans (abs_sin_le_abs.trans (dy_le (land j)))
  have hl : x^799 ≤ x := by simpa using h.mono (i:=1) (j:=799)
  linarith only [he,end_near h hd hj,h.inner,h.pos,hl]

theorem end_shift (hL : 4 ∣ L) (h : Scale x L α B w)
    (hd : Tame (1/x) d) (hj : endpoint w d j ≠ 0) :
    |radialIndex w (𝑺+j) - -(location w j).1| ≤ x^2 := by
  have hh := g_mixed Q 0 (land j)
  rw [add_zero,tip_g,sub_zero,norm_zero,add_zero] at hh
  have hm : Mid.linear Q (land j) = w * -(location w j).1 := by
    rw [scaled h.width j]
    simp [Mid.linear,Q]
  rw [hm,(carrier_rep hL j).band] at hh
  have hw := h.width
  rw [radialIndex,show -(location w j).1 = w * -(location w j).1 / w from
    (mul_div_cancel_left₀ _ hw.ne').symm,←sub_div,abs_div,abs_of_pos hw,div_le_iff₀ hw]
  refine hh.trans ?_
  have hu := end_near h hd hj
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)) hu
    (norm_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg h.pos.le _))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.low (sq_nonneg _))
  rw [mul_assoc,←pow_add,←pow_add]
  exact h.drop

theorem end_floor (hL : 4 ∣ L) (h : Scale x L α B w)
    (hd : Tame C d) (hc : C ≤ 1/x) (hj : endpoint w d j ≠ 0) :
    1 ≤ 2*C * |radialIndex w (𝑺+j)| := by
  have hx := h.pos
  have hh := abs_sub_abs_le_abs_sub (-(location w j).1) (radialIndex w (𝑺+j))
  rw [abs_neg,abs_sub_comm] at hh
  have he := hh.trans (end_shift hL h (hd.mono hc) hj)
  have hf := mul_le_mul_of_nonneg_left he (by linarith only [hd.one] : 0 ≤ C)
  have hu : C*x^2 ≤ x := (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq
    (by field_simp)
  linarith only [hd.apart _ hj,hf,hu,h.size]

end Offset
end Moat
