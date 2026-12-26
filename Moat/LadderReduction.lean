module

public import Moat.LadderSelect

/-! # Reduction of the full canonical problem to the local angular sum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ladder
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan

variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C : ℝ}
    {f g : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}

open Moat.Screen Moat.Bridge
variable {m : ℕ} {H : ℝ} {I : Type} [Fintype I] {Q : I → Site L → ℝ}


theorem total (hψ : State .hard N ψ) (p : Parameters L N n δ d h w r a b)
    (hz : Frame r Z) (e : Geometry L j H r d w) (he : kinetic ψ ≤ H^2*N)
    (hc : Cover d m) :
    |remotePair ψ (Bridge.read Z r d h w b (record Z r w d m) p.apos) d w| ≤
      ∑ i : Fin m, cost ψ N j H r d w a b (width d i) := by
  rw [Bridge.read,Fan.partition hc (by linarith only [e.factor,e.rpos] : 100*r ≤ 8*d)
    (Fan.centered hz.admissible ψ _)]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => paid hψ p hz e he i rfl (hc.top i))

theorem collect (hψ : State .hard N ψ) (p : Parameters L N n δ d h w r a b)
    (e : Geometry L j H r d w) (he : kinetic ψ ≤ H^2*N) (hc : Cover d m) :
    Spectral.mass ψ (innerCut L d h) ≤ Bridge.fee ψ N n δ d h w r a b +
      4 * ∑ i : Fin m, cost ψ N j H r d w a b (width d i) := by
  have hz := Pane.frame p.rpos (by linarith only [p.small,p.endpt]) p.gridR
  exact (Bridge.collect hψ p hz.admissible (away hc.pos h _ r w m)
    (record_mass hψ hz.admissible hc.pos w m)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (total hψ p hz e he hc) (by norm_num)))

open Moat.Side Moat.Seam

theorem reduction (hψ : State .hard N ψ) (p : Parameters L N n δ d h w r a b)
    (hp : 100000000*h ≤ δ^2) (hn : (N:ℝ) ≤ h*volume L) (hj : 4^n*h ≤ 12)
    (e : Geometry L j H r d w) (hE : kinetic ψ ≤ H^2*N) :
    ∃ (m : ℕ) (φ : Wave (Site L)), m ≤ n ∧ Cover d m ∧ State .hard N φ ∧
      kinetic φ = kinetic ψ ∧ escaped φ N δ h ≤ Bridge.loss φ N n δ h ∧
      (N:ℝ) ≤ Bridge.loss φ N n δ h + 2*Bridge.fee φ N n δ d h w r a b +
        8*∑ i : Fin m, cost φ N j H r d w a b (width d i) := by
  have h₁ : δ ≤ 1/1000 := by linarith only [p.start,p.small]
  have h₂ : h ≤ δ := by nlinarith only [hp,h₁,p.delta]
  have h₃ {φ : Wave (Site L)} (hf : State .hard N φ) :
      escaped φ N δ h ≤ Bridge.loss φ N n δ h := by
    rw [escaped,Bridge.loss]
    linarith only [concentration hf p.delta h₁ p.low le_rfl p.narrow h₂ p.low le_rfl
      p.fine hn hp n p.stop hj]
  have h₄ := tip_mass ψ p.delta p.start (by linarith only [p.small]) p.narrow le_rfl
  obtain ⟨φ,hφ,hk,ha⟩ : ∃ φ, State .hard N φ ∧ kinetic φ = kinetic ψ ∧
      (N:ℝ) ≤ Bridge.loss φ N n δ h + 2*Spectral.mass φ (innerCut L d h) := by
    have hu := h₃ hψ
    rw [escaped] at hu
    rcases le_total (Spectral.mass (rotated ψ) (innerCut L d h))
      (Spectral.mass ψ (innerCut L d h)) with hx|hx
    · exact ⟨ψ,hψ,rfl,by linarith only [h₄,hx,hu]⟩
    refine ⟨rotated ψ,turn_state hψ,turn_kinetic ψ,?_⟩
    rw [show Bridge.loss (rotated ψ) N n δ h = Bridge.loss ψ N n δ h by
      simp only [Bridge.loss,turn_kinetic,arcCost_turn]]
    linarith only [h₄,hx,hu]
  have he : 1 ≤ width d n := by
    refine le_trans (b:=4^n*h) (by linarith only [p.stop]) ?_
    exact mul_le_mul_of_nonneg_left (by linarith only [p.grow,p.span,p.endpt,p.toScales.pos])
      (by positivity)
  obtain ⟨m,hm,hc⟩ := cover p.toScales.pos he
  exact ⟨m,φ,hm,hc,hφ,hk,h₃ hφ,by linarith only [ha,collect hφ p e (hk.le.trans hE) hc]⟩


end Ladder
end Moat
