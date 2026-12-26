module

public import Moat.ApertureSum
public import Moat.WingEstimate

/-! # One record and the aperture estimate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Aperture
open Moat.Chords Moat.Side Moat.Across Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q z : Site L} {Z Y : Finset (Site L)} {d t r u v : ℝ}

open Moat.Record
variable {N : ℕ} {ψ : Wave (Site L)} {T : Tag L} {f g : Site L → ℝ}
variable {δ h q b : ℝ}

def wingCost (ψ : Wave (Site L)) (N j : ℕ) (δ d h q b : ℝ) :=
  (N:ℝ)/16 + 72*cost ψ h +
    6*√(escapeCost ψ N j δ h h q * (5*N)) +
    4*(faceCost ψ N j (8*d) q + 36*cost ψ h) +
    16*b*(faceCost ψ N j d q + 36*cost ψ d + 4000*toll ψ N d h)

theorem wing (hψ : State .hard N ψ)
    (hδ : 0 < δ) (hd : 32*δ ≤ d) (hd' : d ≤ 1/8000)
    (hq : 0 < q) (hqr : q ≤ h) (hhδ : h ≤ δ)
    (hrt : h ≤ 16*δ^2) (hqδ : 100000000*q ≤ δ^2)
    (hL : 1 ≤ q*L) (hn : (N:ℝ) ≤ q*volume L)
    (ha : 1000000*d*h*volume L ≤ N) (hb : 1 ≤ b) (hbr : h ≤ b^2*d*h)
    (j : ℕ) (hj : 3 ≤ 4^j*q) (hj' : 4^j*q ≤ 12) :
    Spectral.mass ψ (innerCut L d h) ≤ wingCost ψ N j δ d h q b := by
  have hv := volume_pos L
  have hr := hq.trans_le hqr
  have hx : 0 < d := by linarith
  have hh' : h ≤ d := by linarith
  obtain ⟨T,U,hT,hU,ht⟩ := one_record hψ hδ hd hd' hr hrt le_rfl hh'
    (hL.trans (mul_le_mul_of_nonneg_right hqr (Nat.cast_nonneg _)))
    (hn.trans (mul_le_mul_of_nonneg_right hqr hv.le)) ha hb hbr
  have he : escaped ψ N δ h ≤ escapeCost ψ N j δ h h q := by
    unfold escaped escapeCost
    linarith only [concentration hψ hδ (by linarith) hr le_rfl hrt hhδ hq hqr
      hL hn hqδ j hj hj']
  have hs := sqrt_le_sqrt (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 5*(N:ℝ)))
  have h₁ := trunc_price hψ hT (by positivity : 0 < 8*d) (by linarith)
    hq hL hn (hqδ.trans (pow_le_pow_left₀ hδ.le (by linarith) 2)) hqr (by linarith) j hj hj'
  have h₂ := transverse hψ hU hx (by linarith)
    hq hL hn (hqδ.trans (pow_le_pow_left₀ hδ.le (by linarith) 2)) hqr hh' j hj hj'
  unfold wingCost
  linarith only [ht,hs,h₁,mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hb)]

theorem wing_turn (ψ : Wave (Site L)) (N j : ℕ) (δ d h q b : ℝ) :
    wingCost (rotated ψ) N j δ d h q b = wingCost ψ N j δ d h q b := by
  simp only [wingCost,toll,cost,escapeCost,faceCost,arcCost_turn,turn_kinetic]

theorem estimate (hψ : State .hard N ψ)
    (hδ : 0 < δ) (hd : 32*δ ≤ d) (hd' : d ≤ 1/8000)
    (hq : 0 < q) (hqr : q ≤ h) (hhδ : h ≤ δ)
    (hrt : h ≤ 16*δ^2) (hqδ : 100000000*q ≤ δ^2)
    (hL : 1 ≤ q*L) (hn : (N:ℝ) ≤ q*volume L)
    (ha : 1000000*d*h*volume L ≤ N) (hb : 1 ≤ b) (hbr : h ≤ b^2*d*h)
    (j : ℕ) (hj : 3 ≤ 4^j*q) (hj' : 4^j*q ≤ 12) :
    (N:ℝ) ≤ 2*wingCost ψ N j δ d h q b + escapeCost ψ N j δ h h q := by
  have hx {φ : Wave (Site L)} (hp : State .hard N φ) :=
    wing hp hδ hd hd' hq hqr hhδ hrt hqδ hL hn ha hb hbr j hj hj'
  have hy := hx (turn_state hψ)
  rw [wing_turn] at hy
  unfold escapeCost
  linarith only [hx hψ,hy,tip_mass ψ hδ hd hd' hrt le_rfl,
    concentration hψ hδ (by linarith) (hq.trans_le hqr) le_rfl hrt hhδ hq hqr
      hL hn hqδ j hj hj']

end Aperture
end Moat
