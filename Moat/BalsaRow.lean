module

public import Moat.BalsaTip

/-! # Uniform finite part of a bare pair with an arbitrary axial displacement
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Balsa
open Contour LZ Tiles Ribbon Chords
open Shear hiding Arc
open Drift hiding step radial
variable {L : ℕ} [NeZero L] {K P v ζ : Site L} {o i : Bool}
    {x w α B p r t a b c d : ℝ} {q k m : Momentum}
set_option exponentiation.threshold 5000

def finite (q : Momentum) (t : ℝ) := R q - log |t|/(π*J q)
def row (w : ℝ) (ζ v : Site L) :=
  bare (ζ-v) (Tariff.band v)-Lime.rate w (jac false v)

omit [NeZero L] in
theorem leading (h : Scale x L α B w) (hv : Fiber.Far α B w v)
    (hj : x ≤ J q) (hd : |J q-jac false v| ≤ x^36) :
    |Lime.rate w (J q)-Lime.rate w (jac false v)| ≤ x^30 := by
  have hx := h.pos
  have h₁ : x ≤ π*J q := hj.trans (le_mul_of_one_le_left (hx.le.trans hj)
    (by linarith only [pi_gt_three]))
  have h₂ : x ≤ jac false v := by linarith only [h.inner,hv.1 false,hx]
  have h₃ := h₂.trans (le_mul_of_one_le_left (hx.le.trans h₂)
    (by linarith only [pi_gt_three] : 1 ≤ π))
  have ht := Gauge.log_scale h.toSmall h.low h.high
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at ht
  have hh : |π*J q-π*jac false v| ≤ x^35 := by
    rw [←mul_sub,abs_mul,abs_of_pos pi_pos]
    exact (mul_le_mul (by linarith only [pi_lt_four] : π ≤ 4) hd (abs_nonneg _)
      (by norm_num)).trans h.drop
  refine (Gauge.fraction hx h₁ h₃ (log (1/w)) (log (1/w))).trans ?_
  rw [sub_self,abs_zero,zero_div,zero_add]
  have hl : |log (1/w)| ≤ 1/x^2 := by linarith only [ht,abs_nonneg (log (1/w))]
  refine (div_le_div_of_nonneg_right (mul_le_mul hl hh (abs_nonneg _) (by positivity))
    (sq_nonneg _)).trans ?_
  rw [show 1/x^2*x^35/x^2=x^31 by field_simp]
  exact h.mono

theorem ma2 (h : Scale x L α B w) (hv : Fiber.Far α B w v)
    (ha : x^805 ≤ height v) (hz : ‖land ζ-Q‖ ≤ x^350)
    (hq : q ∈ curve) (hj : x ≤ J q) (hk : ‖q-land v‖ ≤ x^350)
    (hd : |J q-jac false v| ≤ x^36) :
    |row w ζ v - finite q (radialIndex w v)| ≤ x^16 := by
  obtain ⟨k,hk',he⟩ := moving h.toSmall hq hj hk hz
  have hh : height v = w*|radialIndex w v| := by
    change |Duet.band v| = _
    rw [radial_eq_band h.width,abs_mul,abs_of_pos h.width]
  have hb := hv.2.trans (h.extent.trans (h.mono (i:=100)))
  rw [hh] at ha hb
  have ht : radialIndex w v ≠ 0 := by
    intro h₀
    rw [h₀,abs_zero,mul_zero] at ha
    exact not_lt_of_ge ha (pow_pos h.pos _)
  have hu := Tiles.ma2 hk' h.fine he h.width ht ha hb
  have hl := leading h hv hj hd
  unfold row finite
  rw [show Tariff.band v = w*radialIndex w v from radial_eq_band h.width _]
  unfold Lime.rate at hl ⊢
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hu,abs_le.mp hl,
    h.mono (i:=17) (j:=30),h.drop (i:=16) (j:=17) (C:=2)]

end Balsa
end Moat
