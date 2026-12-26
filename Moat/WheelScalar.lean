module

public import Moat.WheelPrice

/-! # Scalar and vector errors of the transition to the selected width
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Wheel
open Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan

variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C : ℝ}
    {f g : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}

open Moat.Screen Moat.Bridge
variable {m : ℕ} {H : ℝ} {I : Type} [Fintype I] {Q : I → Site L → ℝ}

open Moat.Ladder


theorem amount_pos (ψ : Wave (Site L)) (H w τ : ℝ) (hr : 0 < r) (hd : 0 < d) :
    0 ≤ amount ψ H r d w τ := by
  have hv := volume_pos L
  unfold amount load Ladder.count weight Spoke.angular
  positivity

theorem scalar (e : Balance L N j H r d w) (hd : d ≤ τ) (hs : t = selected r w τ)
    (ψ : Wave (Site L)) :
    Ladder.fee L τ (H*Ladder.count ψ H τ) (Ladder.count ψ H τ) t ≤
      H*amount ψ H r d w τ := by
  have hr := e.toGeometry.rpos
  have hp := e.toGeometry.dpos
  have hv := volume_pos L
  have hl := e.pos
  have ht := (e.toGeometry.lowest hd).trans_eq hs.symm
  have hτ := hp.trans_le hd
  have hw : 0 ≤ √r*volume L*weight d τ := by unfold weight Spoke.angular;positivity
  rw [Ladder.fee,sqrt_mul hτ.le,amount,load,←hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add
    (le_add_of_nonneg_left hw) (div_le_div_of_nonneg_left
      (sq_nonneg (Ladder.count ψ H τ)) (by positivity) ht)) hl.le)
  exact le_of_eq (by ring)

theorem add_price (e : Balance L N j H r d w) (hd : d ≤ τ) (hs : t = selected r w τ)
    (hA : 0 ≤ A) (hB : √τ*√t*√(volume L)*A ≤ B) :
    Ladder.rate τ t (margin r w) coupling*(H*√N*A) ≤ 10^13*H*B := by
  have hp := e.pos
  linarith only [mul_le_mul_of_nonneg_right (price_le e hd hs) (mul_nonneg hp.le hA),
    mul_le_mul_of_nonneg_left hB hp.le]

theorem vector (e : Balance L N j H r d w) (hd : d ≤ τ) (hs : t = selected r w τ)
    (ψ : Wave (Site L)) :
    Ladder.rate τ t (margin r w) coupling*Ladder.fee L r (H*√N) (Ladder.count ψ H τ) t ≤
      10^13*H*amount ψ H r d w τ := by
  have hr := e.toGeometry.rpos
  have hp := e.toGeometry.dpos
  have hv := volume_pos L
  have ht := e.pos.trans_le (e.low.trans ((e.toGeometry.lowest hd).trans_eq hs.symm))
  have hc := Ladder.count_pos ψ H τ
  rw [Ladder.fee]
  refine add_price e hd hs (by positivity) ?_
  rw [sqrt_mul hr.le,mul_add,amount,load,←hs,
    show √τ*√t*√(volume L)*(√r*√(volume L)/√t)=√r*volume L*√τ by
      field_simp;rw [sq_sqrt hv.le]]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  apply add_le_add
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold weight Spoke.angular
    linarith only [sqrt_nonneg (√τ),sqrt_nonneg (d/τ)]
  · exact le_of_eq (by field_simp;rw [sq_sqrt ht.le];ring)

end Wheel
end Moat
