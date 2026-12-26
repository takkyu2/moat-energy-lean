module

public import Moat.AcrossLevels
public import Moat.RecordSignal

/-! # Removal of the total-momentum contribution on transverse pairs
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


open Moat.Record

def errorKernel (ψ : Wave (Site L)) (M : Family L Unit Unit) (d : ℝ) (Z : Finset (Site L)) :=
  bundle ψ M (mask L d - smear Z (smearData L d))

theorem smooth_cross (Z : Finset (Site L)) (d : ℝ) (i j : Unit) :
    smear Z (smearData L d) i j = lifted Z (lift d) := by
  rw [lifted_smooth]
  rfl

theorem error_sym (ψ : Wave (Site L)) (M : Family L Unit Unit)
    (d : ℝ) (Z : Finset (Site L)) : Spectral.Symmetric (errorKernel ψ M d Z) := by
  intro k q
  simp only [errorKernel,bundle,Fintype.sum_unique,Pi.sub_apply,smooth_cross,mask]
  rw [lifted_sym Z _ k q,atom_comm _ _ k q,cross_flip d k q]

theorem cross_rect (ψ : Wave (Site L)) (T : Tag L) (d : ℝ) (S : Finset (Site L)) :
    rect (paired ψ T (cross d)) S S =
      P ψ T (cut S (near d)) (cut S (far d)) := by
  have he : (∑ k ∈ S, ∑ q ∈ S, near d q * far d k * Spectral.atom ψ T k q) =
      ∑ k ∈ S, ∑ q ∈ S, near d k * far d q * Spectral.atom ψ T k q := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [atom_comm]
  rw [P,←rect_bill]
  simp only [rect,paired,cross,rank,div_mul_eq_mul_div,add_mul,←sum_div,sum_add_distrib]
  rw [he]
  ring

theorem error_full (hψ : State .hard N ψ) (T : Tag L) (d : ℝ) (Z : Finset (Site L)) :
    rect (errorKernel ψ (fun x _ _ => T x) d Z) univ univ = P ψ T (near d) (far d) := by
  unfold errorKernel
  rw [rect_bundle_sub,rect_bundle,rect_bundle]
  simp only [Fintype.sum_unique,smooth_cross,lifted_kill hψ.fits,sub_zero,mask]
  rw [cross_rect]
  have hc (f : Site L → ℝ) : cut univ f = f := by funext k; simp [cut]
  rw [hc,hc]

theorem error_bound (hψ : State rep N ψ) (hm : Free M)
    (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hh : 0 < h) (hL : 1 ≤ h*L) (hn : (N:ℝ) ≤ h*volume L) (hz : Padded h Z)
    (j : ℕ) (hj : 4^j*h ≤ 12) :
    |level (errorKernel ψ M d Z) (4^j*h)| ≤
      fee L N d h (4*partialCap d h 0) (4*(↑(0:ℕ)+1))*√N +
      ∑ i ∈ range (j+1), increment ψ N i d h := by
  induction j with
  | zero =>
    have he := total_charge hψ hm hd hd' hh hL hn hz 0 hj
    rw [pow_zero,one_mul] at he ⊢
    have hp := (cap_nonneg d (by positivity : 0 ≤ 4^0*h)).trans (partialCap_last d hh 0)
    refine (he _ _ (subset_refl _) (subset_refl _)).trans (le_add_of_le_of_nonneg ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (occ_le hψ _))
        (fee_nonneg L N hd h (by positivity) (by positivity))
    exact sum_nonneg fun i _ => increment_pos ψ N i hd hh
  | succ j ih =>
    have ht : 0 < 4^j*h := by positivity
    have he := total_charge hψ hm hd hd' hh hL hn hz (j+1) hj
    have hp := (cap_nonneg d (by positivity : 0 ≤ 4^(j+1)*h)).trans (partialCap_last d hh (j+1))
    rw [pow_succ',mul_assoc] at he hj ⊢
    have hs := he.step (error_sym ψ M d Z)
      (fee_nonneg L N hd _ (by positivity) (by positivity)) ht
    have hi := increment_eq ψ N j d hh
    rw [pow_succ',mul_assoc (4:ℝ) (4^j) h] at hi
    rw [hi] at hs
    rw [sum_range_succ _ (j+1),←add_assoc]
    rw [add_comm]
    exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans hs)).trans
      (add_le_add le_rfl (ih (by linarith)))


theorem price (hψ : State .hard N ψ) {T : Tag L} (hs : Solo T)
    (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hh : 0 < h) (hL : 1 ≤ h*L) (hn : (N:ℝ) ≤ h*volume L) (hh' : 100000000*h ≤ d^2)
    (j : ℕ) (hj : 3 ≤ 4^j*h) (hj' : 4^j*h ≤ 12) :
    |P ψ T (near d) (far d)| ≤ faceCost ψ N j d h := by
  have h₀ : h ≤ 4^j*h := le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num))
  obtain ⟨Z,hz⟩ := padded_exists (L:=L) hh (h₀.trans hj')
  have he := (error_bound hψ hs hd hd' hh hL hn hz j hj').trans (cost_sum ψ N j hd hh hh')
  rw [level,shell_full L hj,error_full hψ] at he
  exact he

end Across
end Moat
