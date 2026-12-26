module

public import Moat.WingTest

/-! # One-record bound with all transverse terms eliminated
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Across
open Moat.Chords Moat.Side
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {d t r u v : ℝ}


open Moat.Dual Moat.Spectral Moat.Record
variable {N : ℕ} {ψ : Wave (Site L)} {T : Tag L} {a b h q : ℝ}
    {f g : Site L → ℝ}

variable {δ : ℝ}


def escapeCost (ψ : Wave (Site L)) (N j : ℕ) (δ r h q : ℝ) :=
  kinetic ψ/r^2 + 4*arcCost ψ N j δ h q

def wingCost (ψ : Wave (Site L)) (N j : ℕ) (δ d r h q b : ℝ) :=
  (N:ℝ)/16 + 72*cost ψ r +
    6*√(escapeCost ψ N j δ r h q * (5*N)) +
    4*(faceCost ψ N j (8*d) q + 36*cost ψ r) +
    16*b*(faceCost ψ N j d q + 36*cost ψ h +
      √(kinetic ψ/r^2 * (2*N)))

theorem wing (hψ : State .hard N ψ)
    (hδ : 0 < δ) (hd : 32*δ ≤ d) (hd' : d ≤ 1/8000)
    (hq : 0 < q) (hqr : q ≤ r) (hrh : r ≤ h) (hhδ : h ≤ δ)
    (hrt : r ≤ 16*δ^2) (hqδ : 100000000*q ≤ δ^2)
    (hL : 1 ≤ q*L) (hn : (N:ℝ) ≤ q*volume L)
    (ha : 1000000*d*h*volume L ≤ N) (hb : 1 ≤ b) (hbr : r ≤ b^2*d*h)
    (j : ℕ) (hj : 3 ≤ 4^j*q) (hj' : 4^j*q ≤ 12) :
    Spectral.mass ψ (innerCut L d h) ≤ wingCost ψ N j δ d r h q b := by
  have hv := volume_pos L
  have hr := hq.trans_le hqr
  have hh := hr.trans_le hrh
  have hx : 0 < d := by linarith
  have hh' : h ≤ d := by linarith
  obtain ⟨T,U,hT,hU,ht⟩ := one_record hψ hδ hd hd' hr hrt hrh hh'
    (hL.trans (mul_le_mul_of_nonneg_right hqr (Nat.cast_nonneg _)))
    (hn.trans (mul_le_mul_of_nonneg_right hqr hv.le)) ha hb hbr
  have he : escaped ψ N δ r ≤ escapeCost ψ N j δ r h q := by
    unfold escaped escapeCost
    linarith only [concentration hψ hδ (by linarith) hr hrh hrt hhδ hq (hqr.trans hrh)
      hL hn hqδ j hj hj']
  have hs := sqrt_le_sqrt (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 5*(N:ℝ)))
  have h₁ := trunc_price hψ hT (by positivity : 0 < 8*d) (by linarith)
    hq hL hn (hqδ.trans (pow_le_pow_left₀ hδ.le (by linarith) 2)) hqr (by linarith) j hj hj'
  have h₂ := two_widths hψ hU hx (by linarith)
    hq hL hn (hqδ.trans (pow_le_pow_left₀ hδ.le (by linarith) 2)) hqr hrh hh' j hj hj'
  have h₃ := sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (by linarith only [ha,show 0 < d*h*volume L by positivity] :
      96*d*h*volume L+(N:ℝ) ≤ 2*N) (div_nonneg (kinetic_nonneg ψ) (sq_nonneg r)))
  unfold wingCost
  linarith only [ht,hs,h₁,mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hb),
    mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans hb)]

theorem wing_turn (ψ : Wave (Site L)) (N j : ℕ) (δ d r h q b : ℝ) :
    wingCost (rotated ψ) N j δ d r h q b = wingCost ψ N j δ d r h q b := by
  simp only [wingCost,cost,escapeCost,faceCost,arcCost_turn,turn_kinetic]

theorem estimate (hψ : State .hard N ψ)
    (hδ : 0 < δ) (hd : 32*δ ≤ d) (hd' : d ≤ 1/8000)
    (hq : 0 < q) (hqr : q ≤ r) (hrh : r ≤ h) (hhδ : h ≤ δ)
    (hrt : r ≤ 16*δ^2) (hqδ : 100000000*q ≤ δ^2)
    (hL : 1 ≤ q*L) (hn : (N:ℝ) ≤ q*volume L)
    (ha : 1000000*d*h*volume L ≤ N) (hb : 1 ≤ b) (hbr : r ≤ b^2*d*h)
    (j : ℕ) (hj : 3 ≤ 4^j*q) (hj' : 4^j*q ≤ 12) :
    (N:ℝ) ≤ 2*wingCost ψ N j δ d r h q b + escapeCost ψ N j δ r h q := by
  have hx {φ : Wave (Site L)} (hp : State .hard N φ) :=
    wing hp hδ hd hd' hq hqr hrh hhδ hrt hqδ hL hn ha hb hbr j hj hj'
  have hy := hx (turn_state hψ)
  rw [wing_turn] at hy
  unfold escapeCost
  linarith only [hx hψ,hy,tip_mass ψ hδ hd hd' hrt hrh,
    concentration hψ hδ (by linarith) (hq.trans_le hqr) hrh hrt hhδ hq (hqr.trans hrh)
      hL hn hqδ j hj hj']

end Across
end Moat
