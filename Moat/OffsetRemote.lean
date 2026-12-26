module

public import Moat.OffsetWindow
public import Moat.OffsetDisk

/-! # Every off-window exchange is dominated by the decaying two-leg row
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

def remote (x α B w : ℝ) (j P : Site L) :=
  if Far α B w P ∧ Far α B w (other P j) ∧ ¬ closeToTip x w j then
    2*value w P*value w (other P j)/energy w j P else 0

def major (x α B w : ℝ) (P l : Site L) :=
  if l ∈ wide x w P then keep α B w l/(radius x w P l)^2 else 0

omit [NeZero L] in
theorem e_nonneg (w : ℝ) (j P : Site L) : 0 ≤ energy w j P :=
  (price_nonneg w P).trans (energy_lower w j P)

omit [NeZero L] in
theorem lower_tip (w : ℝ) (j P : Site L) : price w (𝑺+j) ≤ energy w j P :=
  le_add_of_nonneg_left (add_nonneg (price_nonneg _ _) (price_nonneg _ _))

omit [NeZero L] in
theorem lower_other (w : ℝ) (j P : Site L) : price w (other P j) ≤ energy w j P :=
  (le_add_of_nonneg_left (price_nonneg w P)).trans
    (le_add_of_nonneg_right (price_nonneg _ _))

omit [NeZero L] in
theorem price_band (hw : 0 < w) (K : Site L) : height K ^2 ≤ w^2 * price w K := by
  change |Duet.band K|^2 ≤ _
  rw [sq_abs,radial_eq_band hw,mul_pow,price]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by unfold cost J; positivity)) (sq_nonneg _)

omit [NeZero L] in
theorem far_value (ha : 0 < α) (hp : Far α B w P) : |value w P| ≤ 1 := by
  have hh : α ≤ J (momentum P) := hp.1 false
  exact response_bound (ha.trans_le (hh.trans (J_le_cost (momentum P)))) _

omit [NeZero L] in
theorem value_sq (ha : 0 < α) (hp : Far α B w P) (hl : Far α B w l) :
    |2*value w P*value w l| ≤ 2 := by
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_of_le_one_right (by positivity) (far_value ha hl)).trans
    (mul_le_of_le_one_right (by norm_num) (far_value ha hp))

theorem major_nonneg (x α B w : ℝ) (P l : Site L) : 0 ≤ major x α B w P l := by
  unfold major
  split
  · exact div_nonneg (keep_nonneg _ _ _ _) (sq_nonneg _)
  exact le_rfl

theorem remote_le (hL : 4 ∣ L) (h : Scale x L α B w) (j P : Site L) :
    |remote x α B w j P| ≤ 2*w^2*major x α B w P (other P j) := by
  rw [remote]
  split
  · rename_i ht
    obtain ⟨hp,hl,hh⟩ := ht
    have hk : depth x w < height (𝑺+j) :=
      lt_of_not_ge fun he => hh (retained_center hL h hp hl he)
    have hw := h.width
    have hq := (depth_pos h).trans hk
    have he : radius x w P (other P j) = height (𝑺+j) := by
      rw [radius,PairLog.depth,tip_sum,max_eq_right ((hl.2.trans (depth_lo h)).trans hk.le),
        max_eq_right hk.le]
    have hu : other P j ∈ wide x w P := mem_sdiff.mpr ⟨mem_univ _,fun ht =>
      (not_le.mpr hk) (he ▸ (mem_filter.mp ht).2)⟩
    have hb := (price_band hw (𝑺+j)).trans (mul_le_mul_of_nonneg_left (lower_tip w j P)
      (sq_nonneg _))
    have hn : 0 < energy w j P := pos_of_mul_pos_right ((sq_pos_of_pos hq).trans_le hb)
      (sq_nonneg w)
    rw [abs_div,abs_of_pos hn,major,ite_eq_left hu,keep,ite_eq_left hl,he,←mul_div_assoc,
      mul_one,div_le_div_iff₀ hn (sq_pos_of_pos hq)]
    exact (mul_le_mul_of_nonneg_right (value_sq h.alpha hp hl) (sq_nonneg _)).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hb (by norm_num))
  rw [abs_zero]
  exact mul_nonneg (by positivity) (major_nonneg ..)

end Offset
end Moat
