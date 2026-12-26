module

public import Moat.FanSteps

/-! # An angularly adapted lower bound for the full hard canonical problem
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Fan
open Moat.Dual Moat.Spectral Moat.Record Moat.Chords Moat.Across
open Moat.Pane Moat.Cloud Moat.SpanPair

variable {L N j m : ℕ} [NeZero L] {ψ : Wave (Site L)} {T : Tag L}
    {r d τ t h w a b : ℝ} {Z : Finset (Site L)} {k l : Site L}
    {f g : Site L → ℝ}

open Moat.Aperture Moat.Screen Moat.Bridge
variable {δ : ℝ} {I : Type} [Fintype I] {Q : I → Site L → ℝ}


theorem centered (hz : Admissible r Z) (ψ : Wave (Site L)) (T : Tag L) :
    Centered ψ (smooth Z r T) r := by
  intro k l h
  by_contra! he
  rw [Screen.atom_smooth hz,Screen.χ,hz.values.2.2 _ he,zero_mul] at h
  contradiction

theorem total (hψ : State .hard N ψ)
    (p : Parameters L N j δ d h r r a b) (hz : Frame r Z)
    (hc : Cover d m) (hr : 10^4*r ≤ 8*d) (hl : 1 ≤ (r*d/4^j)*L) :
    |remotePair ψ (Bridge.read Z r d h r b (register Z r d m) p.apos) d r| ≤
      ∑ i : Fin m, expense ψ N j r (width d i) h a b := by
  have hp := p.rpos
  rw [Bridge.read,partition hc (by linarith : 100*r ≤ 8*d) (centered hz.admissible ψ _)]
  refine (abs_sum_le_sum_abs ..).trans <| sum_le_sum fun i _ => ?_
  have hd := width_base hc.pos i
  exact paid hψ p hz i rfl (hc.top i) (hr.trans hd) (hl.trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hd,hc.pos]) hp.le)
      (by positivity)) (Nat.cast_nonneg _)))

theorem collect (hψ : State .hard N ψ)
    (p : Parameters L N j δ d h r r a b)
    (hc : Cover d m) (hr : 10^4*r ≤ 8*d) (hl : 1 ≤ (r*d/4^j)*L) :
    Spectral.mass ψ (innerCut L d h) ≤ Bridge.fee ψ N j δ d h r r a b +
      4 * ∑ i : Fin m, expense ψ N j r (width d i) h a b := by
  have hz := Pane.frame p.rpos (by linarith only [p.small,p.endpt]) p.gridR
  exact (Bridge.collect hψ p hz.admissible (away hc.pos h _ r m)
    (register_mass hψ hz.admissible hc.pos m)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (total hψ p hz hc hr hl) (by norm_num)))

open Moat.Side Moat.Seam

theorem reduction (hψ : State .hard N ψ) (p : Parameters L N j δ d h r r a b)
    (hp : 100000000*h ≤ δ^2) (hn : (N:ℝ) ≤ h*volume L) (hj : 4^j*h ≤ 12)
    (hr : 10^4*r ≤ 8*d) (hl : 1 ≤ (r*d/4^j)*L) :
    ∃ (m : ℕ) (φ : Wave (Site L)), m ≤ j ∧ Cover d m ∧ State .hard N φ ∧
      kinetic φ = kinetic ψ ∧ escaped φ N δ h ≤ Bridge.loss φ N j δ h ∧
      (N:ℝ) ≤ Bridge.loss φ N j δ h + 2*Bridge.fee φ N j δ d h r r a b +
        8*∑ i : Fin m, expense φ N j r (width d i) h a b := by
  have h₁ : δ ≤ 1/1000 := by linarith only [p.start,p.small]
  have h₂ : h ≤ δ := by nlinarith only [hp,h₁,p.delta]
  have h₃ {φ : Wave (Site L)} (hf : State .hard N φ) :
      escaped φ N δ h ≤ Bridge.loss φ N j δ h := by
    rw [escaped,Bridge.loss]
    linarith only [concentration hf p.delta h₁ p.low le_rfl p.narrow h₂ p.low le_rfl
      p.fine hn hp j p.stop hj]
  have h₄ := tip_mass ψ p.delta p.start (by linarith only [p.small]) p.narrow le_rfl
  obtain ⟨φ,hφ,hk,ha⟩ : ∃ φ, State .hard N φ ∧ kinetic φ = kinetic ψ ∧
      (N:ℝ) ≤ Bridge.loss φ N j δ h + 2*Spectral.mass φ (innerCut L d h) := by
    have hu := h₃ hψ
    rw [escaped] at hu
    rcases le_total (Spectral.mass (rotated ψ) (innerCut L d h))
      (Spectral.mass ψ (innerCut L d h)) with hx|hx
    · exact ⟨ψ,hψ,rfl,by linarith only [h₄,hx,hu]⟩
    refine ⟨rotated ψ,turn_state hψ,turn_kinetic ψ,?_⟩
    rw [show Bridge.loss (rotated ψ) N j δ h = Bridge.loss ψ N j δ h by
      simp only [Bridge.loss,turn_kinetic,arcCost_turn]]
    linarith only [h₄,hx,hu]
  have he : 1 ≤ width d j := by
    refine le_trans (b:=4^j*h) (by linarith only [p.stop]) ?_
    exact mul_le_mul_of_nonneg_left (by linarith only [p.grow,p.endpt,p.toScales.pos])
      (by positivity)
  obtain ⟨m,hm,hc⟩ := cover p.toScales.pos he
  exact ⟨m,φ,hm,hc,hφ,hk,h₃ hφ,by linarith only [ha,collect hφ p hc hr hl]⟩

end Fan
end Moat
