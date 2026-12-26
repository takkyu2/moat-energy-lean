module

public import Moat.BridgeSignal

/-! # One full radial window, reduced to a vector of transverse pairs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Bridge
open Moat.Seam
open Moat.Opposite
open Moat.Chords Moat.Across Moat.Aperture
variable {L : ℕ} [NeZero L] {k l : Site L} {d r t h u v x y z : ℝ}


open Moat.Spectral Moat.Dual Moat.Cloud Moat.Record
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion}
    {Z Y : Finset (Site L)} {T U : Tag L}
    {a b : ℝ} {f m : Site L → ℝ}

variable {δ : ℝ}

variable {w D : ℝ}

open Moat.Screen
variable {j : ℕ} {I : Type} [Fintype I] {Q : I → Site L → ℝ}


def across (ψ : Wave (Site L)) (M : Family L Unit I) (d w : ℝ) (D : I → Site L → ℝ) :=
  Localized.line M ψ (innerCut L d w) D

theorem cross_eq (p : Parameters L N j δ d h w r a b) (hz : Admissible r Z)
    (D : I → Site L → ℝ) {c : ℝ} (hc : 0 < c)
    (hh : ∀ k l, χ Z r (k+l)*outerCut L d w k*outerCut L d w l = ∑ i, D i k*Q i l)
    (ψ : Wave (Site L)) :
    remotePair ψ (read Z r d h w b Q p.apos) d w =
      c * across ψ (Screen.bundle c Q (value Z r d h w b Q p.apos)) d w D := by
  rw [remotePair,read,Screen.transfer hz _ _ _ _ _ _ _ hh,across,Localized.line,mul_sum]
  exact sum_congr rfl fun i _ => Screen.P_divided hc ψ _ _ _

theorem cost_bound (p : Parameters L N j δ d h w r a b) (hz : Admissible r Z) :
    takeCost (back Z r (outerCut L d w)) a b ≤ √(1/b^2 + 64000000*w/a) := by
  have hv := volume_pos L
  apply sqrt_le_sqrt
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ p.apos.le
  rw [div_le_iff₀ hv]
  linarith only [back_area hz (outerCut L d w),outer_area d p.wpos p.large]

theorem record (hψ : State .hard N ψ) (p : Parameters L N j δ d h w r a b)
    (hz : Admissible r Z) :
    ∃ M : Family L Unit (Site L), Free M ∧
      Spectral.mass ψ (innerCut L d h) ≤ fee ψ N j δ d h w r a b +
        4*√(1/b^2 + 64000000*w/a)*|across ψ M d w (front Z (outerCut L d w))| := by
  let Q := back Z r (outerCut L d w)
  have he := p.toScales.pos
  have ho (i k : Site L) : Q i k * innerCut L d h k = 0 := by
    rw [show Q i k = _*outerCut L d w k/√(Z.card:ℝ) from rfl,
      div_mul_eq_mul_div,mul_assoc,mul_comm (outerCut L d w k),
      apart_cut he h w k,mul_zero,zero_div]
  have hm : ∑ i, Spectral.mass ψ (Q i) ≤ 90000000*N := by
    refine (back_mass hz ψ (outerCut L d w)).trans ?_
    linarith only [(outer_unit L d w).mass_le hψ,Nat.cast_nonneg (α:=ℝ) N]
  let c := √(1/b^2 + 64000000*w/a)
  have hc : 0 < c := by
    have := p.apos
    have := p.beta
    have := p.wpos
    unfold c
    positivity
  let M := Screen.bundle c Q (value Z r d h w b Q p.apos)
  have ht : Free M :=
    moves p.beta p.apos p.bounded Z r (strip L d h w) Q (Function.Embedding.refl _) hc
      (cost_bound p hz)
  have hx := collect hψ p hz ho hm
  rw [cross_eq p hz (front Z (outerCut L d w)) hc (split_exact Z r _ _),
    abs_mul,abs_of_pos hc,←mul_assoc] at hx
  exact ⟨M,ht,hx⟩

open Moat.Side

def loss (ψ : Wave (Site L)) (N j : ℕ) (δ h : ℝ) :=
  kinetic ψ/h^2 + 4*arcCost ψ N j δ h h

theorem reduction (hψ : State .hard N ψ) (p : Parameters L N j δ d h w r a b)
    (hz : Admissible r Z) (hp : 100000000*h ≤ δ^2)
    (hn : (N:ℝ) ≤ h*volume L) (hj : 4^j*h ≤ 12) :
    ∃ φ : Wave (Site L), State .hard N φ ∧ kinetic φ = kinetic ψ ∧
      escaped φ N δ h ≤ loss φ N j δ h ∧
      ∃ M : Family L Unit (Site L), Free M ∧
        (N:ℝ) ≤ loss φ N j δ h + 2*fee φ N j δ d h w r a b +
          8*√(1/b^2 + 64000000*w/a)*|across φ M d w (front Z (outerCut L d w))| := by
  have h₁ : δ ≤ 1/1000 := by linarith only [p.start,p.small]
  have h₂ : h ≤ δ := by nlinarith only [hp,h₁,p.delta]
  have h₃ {φ : Wave (Site L)} (hf : State .hard N φ) : escaped φ N δ h ≤ loss φ N j δ h := by
    rw [escaped,Bridge.loss]
    linarith only [concentration hf p.delta h₁ p.low le_rfl p.narrow h₂ p.low le_rfl
      p.fine hn hp j p.stop hj]
  have h₄ := tip_mass ψ p.delta p.start (by linarith only [p.small]) p.narrow le_rfl
  obtain ⟨φ,hφ,hk,ha⟩ : ∃ φ, State .hard N φ ∧ kinetic φ = kinetic ψ ∧
      (N:ℝ) ≤ loss φ N j δ h + 2*Spectral.mass φ (innerCut L d h) := by
    have hu := h₃ hψ
    rw [escaped] at hu
    rcases le_total (Spectral.mass (rotated ψ) (innerCut L d h))
      (Spectral.mass ψ (innerCut L d h)) with hx|hx
    · exact ⟨ψ,hψ,rfl,by linarith only [h₄,hx,hu]⟩
    refine ⟨rotated ψ,turn_state hψ,turn_kinetic ψ,?_⟩
    rw [show loss (rotated ψ) N j δ h = loss ψ N j δ h by
      simp only [Bridge.loss,turn_kinetic,arcCost_turn]]
    linarith only [h₄,hx,hu]
  obtain ⟨M,hm,he⟩ := record hφ p hz
  exact ⟨φ,hφ,hk,h₃ hφ,M,hm,by linarith only [ha,he]⟩

end Bridge
end Moat
