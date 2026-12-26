module

public import Moat.OffsetEnd
public import Moat.OffsetRemote
public import Moat.GaugeLimit

/-! # Summable radial bounds on the support of an endpoint profile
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

omit [NeZero L] in
theorem height_eq (hw : 0 < w) (P : Site L) : height P = w * |radialIndex w P| := by
  change |Duet.band P| = _
  rw [radial_eq_band hw,abs_mul,abs_of_pos hw]

omit [NeZero L] in
theorem weight_form (hw : 0 < w) (P : Site L) :
    Track.weight w P = 1/(1+|radialIndex w P|)^2 := by
  rw [Track.weight,height_eq hw]
  field_simp

omit [NeZero L] in
theorem band_sq (w : ℝ) (P : Site L) : (radialIndex w P)^2 ≤ price w P :=
  le_add_of_nonneg_right (by unfold cost J; positivity)

theorem end_price (hL : 4 ∣ L) (h : Scale x L α B w)
    (hd : Tame C d) (hc : C ≤ 1/x) (hj : endpoint w d j ≠ 0) (P : Site L) :
    1 ≤ 4*C^2*energy w j P := by
  have ht := pow_le_pow_left₀ zero_le_one (end_floor hL h hd hc hj) 2
  rw [one_pow,mul_pow,sq_abs,mul_pow,show (2:ℝ)^2 = 4 by norm_num] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    ((band_sq w (𝑺+j)).trans (lower_tip w j P)) (by positivity))

theorem end_positive (hL : 4 ∣ L) (h : Scale x L α B w)
    (hd : Tame C d) (hc : C ≤ 1/x) (hj : endpoint w d j ≠ 0) (P : Site L) :
    0 < energy w j P :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (end_price hL h hd hc hj P)) (by positivity)

theorem radial_major (hw : 0 < w) (hc : 1 ≤ C) (he : 1 ≤ 4*C^2*a)
    (ha : price w P ≤ a) : 1/a ≤ 16*C^2 * Track.weight w P := by
  have hp : 0 < a := pos_of_mul_pos_right (zero_lt_one.trans_le he) (by positivity)
  have hh : (radialIndex w P)^2 ≤ 4*C^2*a := ((band_sq w P).trans ha).trans
    (le_mul_of_one_le_left hp.le (by nlinarith))
  rw [weight_form hw,←mul_div_assoc,div_le_div_iff₀ hp (by positivity)]
  have hu := sq_nonneg (1-|radialIndex w P|)
  rw [sub_sq,sq_abs] at hu
  rw [one_mul,add_sq,sq_abs]
  linarith only [hu,he,hh]

omit [NeZero L] in
theorem zed_bound (ha : 0 < α) (B w : ℝ) (P : Site L) :
    |Gauge.zed α B w P| ≤ 1 := by
  by_cases hp : Far α B w P
  · rw [Gauge.zed,Gauge.pick_value hp]
    exact far_value ha hp
  simp [Gauge.zed,Gauge.pick,Gauge.trim,hp]

theorem mixed_bound (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : 1 ≤ C) (hr : |r| ≤ C) :
    |(2*(a+b)+r)*r| ≤ 5*C^2 := by
  rw [abs_mul]
  have hh : |2*(a+b)+r| ≤ 5*C := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_add_le a b,ha,hb,hc,hr]
  exact (mul_le_mul hh hr (abs_nonneg _) (by linarith)).trans_eq (by ring)

end Offset
end Moat
