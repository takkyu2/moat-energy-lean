module

public import Moat.SideMass
public import Moat.SideTurn
public import Moat.AxisCost

/-! # Concentration in four axis neighborhoods for arbitrary hard-core states
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Side
open Moat.Chords Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v : ℝ}


open Moat.Spectral Moat.Localized Moat.Dual
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R : Finset (Site L)}
    {a b c e r h : ℝ}

variable {M : Family L (CenterIndex d) (CenterIndex d)}


theorem arcCost_turn (ψ : Wave (Site L)) (N j : ℕ) (d t q : ℝ) :
    arcCost (rotated ψ) N j d t q = arcCost ψ N j d t q := by
  simp only [arcCost,faceCost,cost,turn_kinetic]

theorem outside {q : ℝ} (hψ : State .hard N ψ)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (hr : 0 < r) (hrt : r ≤ t) (hrd : r ≤ 16*d^2)
    (htd : t ≤ d) (hq : 0 < q) (hqt : q ≤ t) (hL : 1 ≤ q * L)
    (hn : (N : ℝ) ≤ q * volume L) (hq' : 100000000*q ≤ d^2)
    (j : ℕ) (hj : 3 ≤ 4^j*q) (hj' : 4^j*q ≤ 12) :
    occ ψ (shell L r \ edges L (16*d^2) r) ≤ 4*arcCost ψ N j d t q := by
  have he {φ : Wave (Site L)} (hp : State .hard N φ) :
      occ φ (doubleArc L d t) ≤ 2*arcCost φ N j d t q := by
    have hh (σ : ℝ) (hs : σ^2 = 1) :=
      arc_occupation hp hd hd' hs htd hq hqt hL hn hq' j hj hj'
    rw [two_mul]
    exact (occ_union ..).trans (add_le_add (hh 1 (by norm_num)) (hh (-1) (by norm_num)))
  refine (occ_mono ψ (away_tips hd hr hrt (by linarith) hrd)).trans ((occ_union ..).trans ?_)
  rw [turn_occ]
  have hh := he (turn_state hψ)
  rw [arcCost_turn] at hh
  linarith only [he hψ,hh]

theorem concentration {q : ℝ} (hψ : State .hard N ψ)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (hr : 0 < r) (hrt : r ≤ t) (hrd : r ≤ 16*d^2)
    (htd : t ≤ d) (hq : 0 < q) (hqt : q ≤ t) (hL : 1 ≤ q * L)
    (hn : (N : ℝ) ≤ q * volume L) (hq' : 100000000*q ≤ d^2)
    (j : ℕ) (hj : 3 ≤ 4^j*q) (hj' : 4^j*q ≤ 12) :
    (N:ℝ) ≤ occ ψ (edges L (16*d^2) r) + kinetic ψ/r^2 + 4*arcCost ψ N j d t q := by
  have ho := outside hψ hd hd' hr hrt hrd htd hq hqt hL hn hq' j hj hj'
  have he := shell_loss hψ hr
  rw [band_mass,←sum_sdiff (edges_subset L (16*d^2) r)] at he
  unfold occ at ho ⊢
  linarith only [he,ho]

theorem axis_control {q : ℝ} (hψ : State .hard N ψ)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (hr : 0 < r) (hrt : r ≤ t) (hrd : r ≤ 16*d^2)
    (htd : t ≤ d) (hq : 0 < q) (hqr : q ≤ r) (hL : 1 ≤ q * L)
    (hn : (N : ℝ) ≤ q * volume L) (hq' : 100000000*q ≤ d^2)
    (j : ℕ) (hj : 3 ≤ 4^j*q) (hj' : 4^j*q ≤ 12)
    (ha : 4*arcCost ψ N j d t q ≤ a) :
    (N:ℝ) ≤ 384*d*r*volume L + kinetic ψ/r^2 + 80*cost ψ r + a + 18*√(r*volume L*a) := by
  have ho := (outside hψ hd hd' hr hrt hrd htd hq (hqr.trans hrt) hL hn hq' j hj hj').trans ha
  have hl := hL.trans (mul_le_mul_of_nonneg_right hqr (Nat.cast_nonneg _))
  have hm := hn.trans (mul_le_mul_of_nonneg_right hqr (volume_pos _).le)
  have he := test_edges hψ hr hl hm (edges_subset L (16*d^2) r) ho
  have hc := edges_card (by nlinarith : 16*d^2 ≤ 1) hr (by linarith) hrd hl
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 16),sqrt_sq hd.le,
    show √(16:ℝ) = 4 by rw [show (16:ℝ)=4^2 by norm_num,sqrt_sq (by norm_num)]] at hc
  linarith only [he,hc]

end Side
end Moat
