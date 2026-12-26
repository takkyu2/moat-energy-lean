module

public import Moat.WheelScalar

/-! # The two global costs with the normalizations of the angular tests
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


theorem volume_piece (e : Balance L N j H r d w) (hd : d ≤ τ) (hs : t = selected r w τ) :
    √τ*√t*√(volume L)*((√j+1)*√(volume L/τ)) ≤
      2*√r*volume L*√(√τ) := by
  have hτ := e.toGeometry.dpos.trans_le hd
  have hv := volume_pos L
  have ht : √t ≤ √w*√(√τ) := by
    rw [←sqrt_mul e.wpos.le,hs]; exact sqrt_le_sqrt (min_le_right ..)
  rw [sqrt_div hv.le,
    show √τ*√t*√(volume L)*((√j+1)*(√(volume L)/√τ)) =
      (√j+1)*√t*volume L by field_simp;rw [sq_sqrt hv.le]]
  linarith only [mul_le_mul_of_nonneg_right ht
    (show 0 ≤ (√j+1)*volume L by positivity),
    mul_le_mul_of_nonneg_right e.steps (show 0 ≤ volume L*√(√τ) by positivity)]

theorem angle_piece (e : Balance L N j H r d w) (hd : d ≤ τ) (hs : t = selected r w τ) :
    √τ*√t*√(volume L)*((√j+1)*(Spoke.angular d τ/(r*τ)*√N)) ≤
      2*√r*volume L*Spoke.angular d τ := by
  have hτ := e.toGeometry.dpos.trans_le hd
  have hv := volume_pos L
  have hr := e.toGeometry.rpos
  have ht : √t ≤ √r*√τ := by
    rw [←sqrt_mul hr.le,hs]; exact sqrt_le_sqrt (min_le_left ..)
  have ha : 0 ≤ Spoke.angular d τ := by unfold Spoke.angular;positivity
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (sqrt_nonneg _))
      (sqrt_nonneg _)) (by positivity)).trans ?_
  rw [e.root,show √τ*(√r*√τ)*√(volume L)*
      ((√j+1)*(Spoke.angular d τ/(r*τ)*(√r*√w*√(volume L)))) =
      (√j+1)*√w*volume L*Spoke.angular d τ by
    field_simp
    rw [sq_sqrt hr.le,sq_sqrt hτ.le,sq_sqrt hv.le]; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e.steps hv.le) ha

theorem local_piece (e : Balance L N j H r d w) (hd : d ≤ τ) (hs : t = selected r w τ)
    (ψ : Wave (Site L)) :
    √τ*√t*√(volume L)*(Ladder.count ψ H τ/(r*τ)) ≤ √(volume L)*load ψ H r w τ := by
  have ht := e.pos.trans_le (e.low.trans ((e.toGeometry.lowest hd).trans_eq hs.symm))
  have hc := Ladder.count_pos ψ H τ
  have hv := volume_pos L
  have ht' : t ≤ r*τ := hs.trans_le (min_le_left ..)
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hc ht ht')
    (by positivity)).trans_eq ?_
  rw [load,←hs]
  field_simp
  rw [sq_sqrt ht.le]
  ring

theorem global (e : Balance L N j H r d w) (hd : d ≤ τ) (hs : t = selected r w τ)
    (ψ : Wave (Site L)) :
    Ladder.rate τ t (margin r w) coupling*Spoke.budget ψ N j H r d τ ≤
      2*10^13*H*amount ψ H r d w τ := by
  have hr := e.toGeometry.rpos
  have hp := e.toGeometry.dpos
  have ht := hp.trans_le hd
  have hv := volume_pos L
  have hL : 0 ≤ √(volume L)*load ψ H r w τ := by unfold load Ladder.count; positivity
  have hp' : 0 ≤ (Ladder.count ψ H τ)^2/(r*d) := by positivity
  rw [Spoke.budget,show 2*10^13*H*amount ψ H r d w τ =
    10^13*H*(2*amount ψ H r d w τ) by ring]
  refine add_price e hd hs (by unfold Spoke.rate Spoke.angular;positivity) ?_
  rw [Spoke.rate,←Ladder.count,amount,weight]
  linarith only [angle_piece e hd hs,volume_piece e hd hs,local_piece e hd hs ψ,hL,hp']

end Wheel
end Moat
