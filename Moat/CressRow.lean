module

public import Moat.BalsaResult

/-! # Continuous radial argument in the finite part on each retained cell
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cress
open Contour LZ Tiles Ribbon Chords
open Shear hiding Arc
open Drift hiding step radial
variable {L : ℕ} [NeZero L] {K P v ζ : Site L} {o i : Bool}
    {x w α B p r t a b c d : ℝ} {q k m : Momentum}
set_option exponentiation.threshold 5000

open MeasureTheory Fiber
variable {e : Contour.Arc} {u : ℝ × ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑭" => Balsa.finite
local notation "𝑸" => Contour.arc e (Prod.fst u)
local notation "𝒕" => radialIndex w K
local notation "𝑯" => Hit x L (p^6) (1/p) w e u K
local notation "𝑶" => Loam.cut p w

theorem high (h : 𝑯) (hk : 𝑶 K) :
    x ≤ |𝒕| ∧ x ≤ |u.2| := by
  have hh := hk.2
  rw [Balsa.radial h.width,mul_comm (p^6),mul_le_mul_iff_right₀ h.width] at hh
  have hm : x^36 ≤ x := by simpa using h.mono (i:=1) (j:=36)
  have hd := (abs_abs_sub_abs_le ..).trans h.index
  constructor <;> linarith only [h.inner,h.pos,hh,abs_le.mp hd,hm]

theorem radial_le (h : 𝑯) : |u.2| ≤ 1/x^3 := by
  have hx := h.pos
  refine h.strip.trans ?_
  have he : 2*x^3 ≤ x := by simpa using h.drop (i:=1) (j:=3) (C:=2)
  refine le_trans (mul_le_mul_of_nonneg_left h.bound (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ hx (by positivity),one_mul]
  exact he

theorem finite_bound (h : 𝑯) (hk : 𝑶 K) : |𝑭 𝑸 u.2| ≤ 1/x^5 := by
  have hx := h.pos
  have hj := h.lower
  have hh : |R 𝑸| ≤ 1/x^3 := by
    refine (LZ.finite_bound 𝑸 h.params.mem (hx.trans_le hj)).trans ?_
    exact (div_le_div₀ (by positivity) (mul_le_mul h.residual (h.angular hj)
      (by positivity) (by positivity)) hx hj).trans_eq (by field_simp)
  have hd : x ≤ π*J 𝑸 := hj.trans (le_mul_of_one_le_left (hx.le.trans hj)
    (by linarith only [pi_gt_three]))
  have hl := Gauge.log_size h.toSmall (high h hk).2 (radial_le h)
  rw [Balsa.finite]
  refine (abs_sub ..).trans ?_
  rw [abs_div,abs_of_pos (hx.trans_le hd)]
  refine (add_le_add hh (div_le_div₀ (by positivity) hl hx hd)).trans ?_
  field_simp
  have hu : x^2 ≤ x := by simpa using h.mono (i:=1) (j:=2)
  linarith only [hu,h.size]

theorem finite_diff (h : 𝑯) (hk : 𝑶 K) :
    |𝑭 𝑸 𝒕-𝑭 𝑸 u.2| ≤ x^34 := by
  have ht := high h hk
  have hx := h.pos
  have hd : x ≤ π*J 𝑸 := h.lower.trans (le_mul_of_one_le_left (hx.le.trans h.lower)
    (by linarith only [pi_gt_three]))
  simp only [Balsa.finite,sub_sub_sub_cancel_left,←sub_div,abs_div,abs_of_pos (hx.trans_le hd)]
  have hh := (Gauge.log_slope hx ht.2 ht.1).trans
    (div_le_div_of_nonneg_right ((abs_abs_sub_abs_le ..).trans (by rw [abs_sub_comm];exact h.index : |u.2 - radialIndex w K| ≤ x^36)) hx.le)
  exact (div_le_div₀ (by positivity) hh hx hd).trans_eq (by field_simp)

theorem row (h : 𝑯) (hk : 𝑶 K) (hz : ‖land ζ-Q‖ ≤ x^350) :
    |Balsa.row w ζ K - 𝑭 𝑸 u.2| ≤ x^15 := by
  have hc : ‖𝑸-land K‖ ≤ x^350 := by
    rw [norm_sub_rev]
    have hh := dist_triangle (land K) (point e w u) 𝑸
    simp only [dist_eq_norm] at hh
    refine hh.trans ?_
    linarith only [land_close h.cell,h.fine,h.near,h.mono (i:=396) (j:=840),
      h.drop (i:=350) (j:=396) (C:=3)]
  have hr := Balsa.ma2 h.toScale hk.1 (Balsa.floor h.toScale hk) hz h.params.mem h.lower hc h.sine
  exact (abs_sub_le _ (𝑭 𝑸 𝒕) _).trans ((add_le_add hr (finite_diff h hk)).trans
    (by linarith only [h.mono (i:=16) (j:=34),h.drop (i:=15) (j:=16) (C:=2)]))

end Cress
end Moat
