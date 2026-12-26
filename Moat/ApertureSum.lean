module

public import Moat.ApertureRadial

/-! # A common radial width for the two arms of the exchange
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

theorem toll_step (ψ : Wave (Site L)) (N : ℕ) (d : ℝ) (hr : 0 < r) :
    toll ψ N d (4*r) ≤ toll ψ N d r/2 := by
  have he : cost ψ (4*r) = cost ψ r / 2 := by
    rw [cost,cost,show volume L * kinetic ψ / (4*r) = (volume L * kinetic ψ / r) / 2^2 by ring,
      Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [toll,toll,he]
  rw [show √(kinetic ψ*N)/(4*r) = √(kinetic ψ*N)/r/4 by ring]
  linarith only [show 0 ≤ √(kinetic ψ*N)/r by positivity]

theorem telescope (hψ : State .hard N ψ) (hs : Solo T) (hd : 0 < d)
    (hd' : d ≤ 1/1000) (hr : 0 < r) (hrd : r ≤ d) (hl : 1 ≤ r*L) :
    |test ψ T d d - test ψ T d r| ≤ 4000*toll ψ N d r := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (d/r) (by norm_num : (1:ℝ) < 4)
  rw [div_lt_iff₀ hr] at hj
  induction j generalizing r with
  | zero =>
    rw [pow_zero,one_mul] at hj
    exact False.elim (not_lt_of_ge hrd hj)
  | succ j ih =>
    rcases le_total d (4*r) with ht | ht
    · exact (step hψ hs hd hd' hr hrd ht le_rfl hl).trans (by linarith only [toll_pos ψ N d hr])
    rw [pow_succ,mul_assoc] at hj
    have he := ih (by positivity : 0 < 4*r) ht (by linarith) hj
    have hh := step hψ hs hd hd' hr (by linarith : r ≤ 4*r) le_rfl ht hl
    refine (abs_sub_le _ (test ψ T d (4*r)) _).trans ?_
    linarith only [he,hh,toll_step ψ N d hr]

theorem transverse {q : ℝ} (hψ : State .hard N ψ) (hs : Solo T)
    (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hq : 0 < q) (hL : 1 ≤ q*L) (hn : (N:ℝ) ≤ q*volume L) (hq' : 100000000*q ≤ d^2)
    (hqr : q ≤ r) (hrd : r ≤ d)
    (j : ℕ) (hj : 3 ≤ 4^j*q) (hj' : 4^j*q ≤ 12) :
    |P ψ T (innerCut L d r) (outerCut L d r)| ≤
      faceCost ψ N j d q + 36*cost ψ d + 4000*toll ψ N d r := by
  have he := trunc_price hψ hs hd hd' hq hL hn hq' (hqr.trans hrd) (by linarith) j hj hj'
  have hh := telescope hψ hs hd hd' (hq.trans_le hqr) hrd
    (hL.trans (mul_le_mul_of_nonneg_right hqr (Nat.cast_nonneg _)))
  rw [abs_sub_comm] at hh
  unfold test at hh
  linarith only [he,hh,abs_sub_abs_le_abs_sub
    (P ψ T (innerCut L d r) (outerCut L d r)) (P ψ T (innerCut L d d) (outerCut L d d))]

end Aperture
end Moat
