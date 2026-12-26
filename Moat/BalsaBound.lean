module

public import Moat.BalsaRow

/-! # Absolute bound independent of density for the clipped bare diagonal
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

def major (b : ℝ) := |residualC| *(1+1/b)/b + (1/b)/(π*b)

theorem logarithm (hb : 0 < b) (ht : b ≤ t) (ht' : t ≤ 1/b) : |log t| ≤ 1/b := by
  have hh : log (1/b) ≤ 1/b := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  rw [abs_le]
  refine ⟨?_,(log_le_log (hb.trans_le ht) ht').trans hh⟩
  rw [one_div,log_inv] at hh
  rw [one_div]
  linarith only [hh,log_le_log hb ht]

theorem finite_le (hb : 0 < b) (hq : q ∈ curve) (hj : b ≤ J q)
    (ht : b ≤ |t|) (ht' : |t| ≤ 1/b) : |finite q t| ≤ major b := by
  have he := logarithm hb ht ht'
  have h₁ : J q ≤ 1 := abs_sin_le_one _
  have h₂ := logarithm hb hj (h₁.trans ((one_le_div hb).mpr (hj.trans h₁)))
  refine (abs_sub ..).trans (add_le_add ((finite_bound q hq (hb.trans_le hj)).trans ?_) ?_)
  · exact div_le_div₀ (by positivity) (mul_le_mul (le_abs_self _) (add_le_add le_rfl h₂)
      (by positivity) (abs_nonneg _)) hb hj
  rw [abs_div,abs_of_pos (mul_pos pi_pos (hb.trans_le hj))]
  exact div_le_div₀ (by positivity) he (by positivity) (mul_le_mul_of_nonneg_left hj pi_pos.le)

def bound (p : ℝ) := 1+major (p^6/2)

omit [NeZero L] in
theorem radial (hw : 0 < w) (v : Site L) :
    height v = w*|radialIndex w v| := by
  change |Duet.band v| = _
  rw [radial_eq_band hw,abs_mul,abs_of_pos hw]

omit [NeZero L] in
theorem floor (h : Scale x L (p^6) (1/p) w) (hv : Loam.cut p w v) : x^805 ≤ height v := by
  have hh : x^4 ≤ x := by simpa using h.mono (i:=1) (j:=4)
  rw [show x^805=x^4*x^801 by ring]
  exact (mul_le_mul (by linarith only [h.inner,h.pos,hh] : x^4 ≤ p^6) h.low
    (pow_nonneg h.pos.le _) (by positivity)).trans hv.2

theorem bounded (h : Scale x L (p^6) (1/p) w) (hp : 0 < p) (hp' : p ≤ 1)
    (hv : Loam.cut p w v) (hz : ‖land ζ-Q‖ ≤ x^350) : |row w ζ v| ≤ bound p := by
  obtain ⟨q,hq,hk,hd,hj⟩ := lift h hv.1
  have he := ma2 h hv.1 (floor h hv) hz hq hj (hk.trans h.mono) (hd.trans h.mono)
  have hh : x^396 ≤ x := by simpa using h.mono (i:=1) (j:=396)
  have h₀ : p^6/2 ≤ J q := by
    linarith only [hv.1.1 false,abs_le.mp hd,h.inner,h.pos,hh]
  have ht : p^6/2 ≤ |radialIndex w v| := by
    have hf := hv.2
    rw [radial h.width,mul_comm (p^6),mul_le_mul_iff_right₀ h.width] at hf
    linarith only [hf,abs_nonneg (radialIndex w v)]
  have h₁ : p^6/2 ≤ p := by
    have hm : p^6 ≤ p := by simpa using pow_le_pow_of_le_one hp.le hp' (by decide : 1 ≤ 6)
    linarith only [hm,hp]
  have hu := (radial_mem h.width hv.1).trans (one_div_le_one_div_of_le (by positivity) h₁)
  have hf := finite_le (by positivity) hq h₀ ht hu
  unfold bound
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp hf,h.cap 16]

end Balsa
end Moat
