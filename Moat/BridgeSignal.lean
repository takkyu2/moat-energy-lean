module

public import Moat.BridgeRecord

/-! # A finite-volume signal with one remote quadratic term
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


def fee (ψ : Wave (Site L)) (N j : ℕ) (δ d h w r a b : ℝ) :=
  4*testNorm r w a b * shellCost ψ N δ d h w +
  44*a*volume L + 16*b^2*(100000000*N) +
  4*omitted ψ N j δ d h r + 4*√(6*N*(kinetic ψ/h^2))/b^2

def remotePair (ψ : Wave (Site L)) (T : Tag L) (d w : ℝ) :=
  P ψ T (outerCut L d w) (outerCut L d w)

theorem target (hψ : State .hard N ψ) (p : Parameters L N j δ d h w r a b)
    (hz : Admissible r Z) (Q : I → Site L → ℝ) :
    P ψ (read Z r d h w b Q p.apos) (innerCut L d h) (innerCut L d h) ≤
      testNorm r w a b * shellCost ψ N δ d h w +
      |remotePair ψ (read Z r d h w b Q p.apos) d w| := by
  have he := testNorm_pos r w a b
  have hh := paired_squares hψ ((limited p hz Q).solo he) p.toScales
    (centered hz ψ _ _) p.endpt p.grow p.span p.points
  have hs := mul_le_mul_of_nonneg_left (abs_le.mp hh).2 he.le
  rw [measurement,mul_add] at hs
  rw [Screen.P_divided he,remotePair,Screen.P_divided he ψ _ (outerCut L d w)]
  linarith only [hs,neg_le_abs (testNorm r w a b * P ψ
      (divided (testNorm r w a b) (read Z r d h w b Q p.apos)) (outerCut L d w) (outerCut L d w))]

theorem collect (hψ : State .hard N ψ) (p : Parameters L N j δ d h w r a b)
    (hz : Admissible r Z) (ho : ∀ i k, Q i k * innerCut L d h k = 0)
    (hm : ∑ i, Spectral.mass ψ (Q i) ≤ 90000000*N) :
    Spectral.mass ψ (innerCut L d h) ≤ fee ψ N j δ d h w r a b +
      4*|remotePair ψ (read Z r d h w b Q p.apos) d w| := by
  have hp := p.toScales.pos
  have hf := inner_unit L d h
  obtain ⟨hg,_,hgf⟩ := strip_props L d p.grow
  have hs := Screen.signal hz p.cheap p.beta p.apos p.bounded hgf ho hψ.unit
  rw [read_eq] at hs
  have h₁ : massCost ψ (innerCut L d h) (strip L d h w) Q ≤ 100000000*N := by
    rw [massCost]
    linarith only [hf.mass_le hψ,hg.mass_le hψ,hm,Nat.cast_nonneg (α:=ℝ) N]
  have h₂ := Seam.remainder hψ (clean_low Z r b (strip L d h w) Q p.apos p.bounded)
    p.toScales (show radii d r from ⟨hp,p.small,p.rpos,by linarith only [hp,p.endpt]⟩)
    p.gridR p.lower p.upper j p.stop hz
  have h₃ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (mul_le_mul (mul_le_mul_of_nonneg_left (hf.mass_le hψ) (by norm_num : (0:ℝ) ≤ 6))
    (inner_loss ψ d p.low p.grow) (mass_nonneg ..) (by positivity))) (by norm_num : (0:ℝ) ≤ 4))
    (sq_nonneg b)
  rw [fee]
  unfold strip at hs
  unfold strip at h₂ h₁
  linarith only [hs,target hψ p hz Q,mul_le_mul_of_nonneg_left h₁ (sq_nonneg b),h₂,h₃]

end Bridge
end Moat
