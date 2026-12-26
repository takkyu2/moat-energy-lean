module

public import Moat.BalsaCurve

/-! # Locate the signed moving endpoint in the principal zone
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

theorem close (h : Small x) (hz : height ζ ≤ x^360)
    (hj : jac false ζ ≤ x^360) (hs : 0 ≤ Chords.s ζ.1) :
    ‖land ζ-Q‖ ≤ x^350 := by
  have hx := pow_pos h.pos 360
  have hu : 2*x^360 ≤ 1/2 := by
    have ht : x^360 ≤ x := by simpa using h.mono (i:=1) (j:=360)
    linarith only [ht,h.size]
  have hc : |Chords.c ζ.1| ≤ 2*x^360 :=
    EdgeMask.axial_cos hz (by change |Chords.s ζ.2| ≤ x^360 at hj;linarith only [hj])
      (by linarith only) hu
  have hd : |Chords.s ζ.1-1| ≤ 2*x^360 := by
    have hm := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [sq_abs] at hm
    have he := Screen.unit_sq (by positivity : 0 ≤ 2*x^360) (by linarith only [hu])
    have hs' := (le_abs_self _).trans (s_range ζ.1)
    have hf := mul_nonneg hs (sub_nonneg.mpr hs')
    rw [abs_le]
    constructor <;> linarith only [hs',hf,hm,he,cs ζ.1,hx]
  have he : |Chords.c ζ.2-1| ≤ 3*x^360 := by
    change |Chords.c ζ.1+Chords.c ζ.2-1| ≤ x^360 at hz
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hz,abs_le.mp hc]
  change |Chords.s ζ.2| ≤ x^360 at hj
  have hr : |actual ζ.1-π/2| ≤ 3*π/2 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (actual_max ζ.1),pi_pos]
  have hr' : |actual ζ.2-0| ≤ 3*π/2 := by
    rw [sub_zero];linarith only [actual_max ζ.2,pi_pos]
  have ht := Mid.recover (by positivity : 0 ≤ 3*x^360) zero_le_one hr
    (by rw [one_mul,(actual_trig _).1,cos_pi_div_two,sub_zero];linarith only [hc,hx])
    (by rw [one_mul,(actual_trig _).2,sin_pi_div_two];linarith only [hd,hx])
  have ht' := Mid.recover (by positivity : 0 ≤ 3*x^360) zero_le_one hr'
    (by rw [one_mul,(actual_trig _).1,cos_zero];exact he)
    (by rw [one_mul,(actual_trig _).2,sin_zero,sub_zero];linarith only [hj,hx])
  rw [one_mul] at ht ht'
  have h₁ := h.drop (i:=350) (j:=360) (C:=36)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (ht.trans (by linarith only [h₁])) (ht'.trans (by linarith only [h₁]))

theorem moving (h : Small x) (hq : q ∈ curve) (hj : x ≤ J q)
    (hk : ‖q-land v‖ ≤ x^350) (hz : ‖land ζ-Q‖ ≤ x^350) :
    ∃ k, Params x k q ∧ Represents (ζ-v) (Q-k) := by
  refine ⟨land v-(land ζ-Q),⟨h,hq,hj,?_⟩,?_⟩
  · rw [show q-(land v-(land ζ-Q))=q-land v+(land ζ-Q) by abel]
    exact (norm_add_le ..).trans (by linarith only [hk,hz,h.drop (i:=320) (j:=350) (C:=2)])
  rw [show Q-(land v-(land ζ-Q)) = land ζ-land v by abel]
  exact (actual_rep ζ).sub (actual_rep v)

end Balsa
end Moat
