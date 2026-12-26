module

public import Moat.WheelRate
public import Moat.LadderReduction

/-! # Summation of all angular sectors and the resulting alternative for every state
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


theorem cost_le (e : Balance L N j H r d w) (hd : d ≤ τ) (ψ : Wave (Site L)) :
    Ladder.cost ψ N j H r d w (margin r w) coupling τ ≤
      10^176*H*amount ψ H r d w τ := by
  have ht := e.pos.trans_le (e.low.trans (e.toGeometry.lowest hd))
  have hc := Ladder.count_pos ψ H τ
  have hF := Ladder.fee_pos L τ (mul_nonneg e.pos.le hc) hc ht
  have hP := mul_nonneg e.pos.le (amount_pos ψ H w τ e.toGeometry.rpos e.toGeometry.dpos)
  have hA := mul_le_mul_of_nonneg_right (norm_le e.toGeometry.rpos e.wpos) hF
  unfold Ladder.cost
  linarith only [hP,hA,scalar e hd rfl ψ,vector e hd rfl ψ,global e hd rfl ψ]

theorem sum_cost {rep : Repulsion} (e : Balance L N j H r d w)
    (hc : Cover d m) (hm : m ≤ j) (hψ : State rep N ψ)
    (he : kinetic ψ ≤ H^2*N) :
    ∑ i : Fin m, Ladder.cost ψ N j H r d w (margin r w) coupling (width d i) ≤
      10^178*H*√r*volume L := by
  refine (sum_le_sum fun i _ => cost_le e
    (by linarith only [hc.pos,width_base hc.pos i]) ψ).trans ?_
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left (amount_sum e hc hm hψ he)
    (mul_nonneg (by norm_num) e.pos.le)).trans_eq ?_
  ring

open Moat.Seam

theorem reduction (hψ : State .hard N ψ)
    (p : Parameters L N n δ d h w r (margin r w) coupling)
    (hp : 100000000*h ≤ δ^2) (hn : (N:ℝ) ≤ h*volume L) (hj : 4^n*h ≤ 12)
    (e : Balance L N j H r d w) (hle : n ≤ j) (hE : kinetic ψ ≤ H^2*N) :
    ∃ φ : Wave (Site L), State .hard N φ ∧ kinetic φ = kinetic ψ ∧
      escaped φ N δ h ≤ Bridge.loss φ N n δ h ∧
      (N:ℝ) ≤ Bridge.loss φ N n δ h +
        2*Bridge.fee φ N n δ d h w r (margin r w) coupling +
        8*10^178*H*√r*volume L := by
  obtain ⟨m,φ,hm,hc,hφ,hk,ha,hb⟩ := Ladder.reduction hψ p hp hn hj e.toGeometry hE
  exact ⟨φ,hφ,hk,ha,by linarith only [hb,sum_cost e hc (hm.trans hle) hφ (hk.le.trans hE)]⟩

end Wheel
end Moat
