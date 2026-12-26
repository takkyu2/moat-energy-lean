module

public import Moat.AcrossDrift

/-! # Averaging the transverse pair at nested radii
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Across
open Moat.Chords Moat.Side
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {d t r u v : ℝ}


open Moat.Dual Moat.Spectral Moat.Localized
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R : Finset (Site L)}
    {a b h : ℝ} {M : Family L Unit Unit}

theorem compare_radii (hψ : State rep N ψ) (hm : Free M)
    (hd : 0 < d) (hd' : d ≤ 1/1000)
    (ht : 0 < t) (hL : 1 ≤ t*L)
    (hr : 0 < r) (hrb : r ≤ b) (hbt : b ≤ t) (hbr : b ≤ 4*r) (hz : Padded r Z) (hy : Padded b Y) :
    Charged (bundle ψ M (smear Y (smearData L d) - smear Z (smearData L d))) ψ
      (shell L t) (fee L N d t (2*cap d b) 2) := by
  rw [smear_difference]
  refine ((relative hψ hm hd hd' ht hL (hr.trans_le hrb) hbt
    (by linarith) hy hz.1).subtract
    (relative hψ hm hd hd' ht hL hr (hrb.trans hbt) hbr hz hy.1)).increase ?_
  rw [fee_add]
  exact fee_mono _ _ hd t (by linarith only [cap_mono d hrb]) (by norm_num)

theorem radius_sum (hψ : State rep N ψ) (hm : Free M)
    (hd : 0 < d) (hd' : d ≤ 1/1000)
    (ht : 0 < t) (ht' : t ≤ 12) (hL : 1 ≤ t*L)
    (hh : 0 < h) (hz : Padded h Z)
    (j : ℕ) (hj : 4^j*h ≤ t) (hy : Padded (4^j*h) Y) :
    Charged (bundle ψ M (smear Y (smearData L d) - smear Z (smearData L d))) ψ
      (shell L t) (fee L N d t (2*partialCap d h j) (2*(j+1))) := by
  induction j generalizing Y with
  | zero =>
    rw [pow_zero,one_mul] at hj hy
    simpa [partialCap] using compare_radii hψ hm hd hd' ht hL hh le_rfl hj
      (by linarith) hz hy
  | succ j ih =>
    rw [pow_succ',mul_assoc] at hj hy
    have h₀ : 0 < 4^j*h := by positivity
    have h₁ : 4^j*h ≤ t := by linarith
    obtain ⟨X,hx⟩ := padded_exists (L:=L) h₀ (h₁.trans ht')
    have he := compare_radii hψ hm hd hd' ht hL h₀ (by linarith) hj le_rfl hx hy
    refine (he.gap (ih h₁ hx)).increase ?_
    rw [fee_add,partialCap_succ]
    exact fee_mono _ _ hd t (by linarith) (by push_cast;linarith)

theorem total_charge (hψ : State rep N ψ) (hm : Free M)
    (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hh : 0 < h) (hL : 1 ≤ h*L) (hn : (N:ℝ) ≤ h*volume L) (hz : Padded h Z)
    (j : ℕ) (hj : 4^j*h ≤ 12) :
    Charged (bundle ψ M (mask L d - smear Z (smearData L d))) ψ (shell L (4^j*h))
      (fee L N d (4^j*h) (4*partialCap d h j) (4*(j+1))) := by
  have ht : 0 < 4^j*h := by positivity
  have he : h ≤ 4^j*h := le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num))
  have hl := hL.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg L))
  have hn' := hn.trans (mul_le_mul_of_nonneg_right he (volume_pos L).le)
  obtain ⟨Y,hy⟩ := padded_exists (L:=L) ht hj
  have h₀ := Across.near_charge hψ hm hd hd' ht hl hn' hy
  have h₁ := radius_sum hψ hm hd hd' ht hj hl hh hz j le_rfl hy
  refine (h₀.gap h₁).increase ?_
  rw [fee_add]
  exact fee_mono _ _ hd _ (by linarith only [partialCap_last d hh j])
    (by linarith [Nat.cast_nonneg (α:=ℝ) j])

end Across
end Moat
