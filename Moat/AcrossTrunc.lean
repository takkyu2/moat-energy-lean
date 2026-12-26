module

public import Moat.AcrossFull

/-! # Simultaneous radial truncation of a transverse matrix element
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


def innerCut (L : ℕ) [NeZero L] (d t : ℝ) := cut (shell L t) (near d)
def outerCut (L : ℕ) [NeZero L] (d t : ℝ) := cut (shell L t) (far d)

theorem raw_price (hψ : State .hard N ψ) (hs : Solo T) (d : ℝ) :
    Priced (paired ψ T (cross d)) ψ N univ 1 := by
  have ha := single_bound (L:=L)
    (fun k => (abs_of_nonneg (near_range d k).1).trans_le (near_range ..).2) univ
  have hb := single_bound (L:=L)
    (fun k => (abs_of_nonneg (far_range d k).1).trans_le (far_range ..).2) univ
  have he := (tensor_price hψ hs ha hb zero_le_one zero_le_one).mean
    (tensor_price hψ hs hb ha zero_le_one zero_le_one)
  have hh : bundle ψ (fun x (_ _ : Unit) => T x)
      (halfSum (tensor (single (near d)) (single (far d)))
        (tensor (single (far d)) (single (near d)))) = paired ψ T (cross d) := by
    funext k l
    simp only [bundle,Fintype.sum_unique,halfSum,tensor,single,rank,paired,cross]
    ring
  rwa [hh,show ((1:ℝ)*1+1*1)/2 = 1 by norm_num] at he

theorem radial_error (hψ : State .hard N ψ) (hs : Solo T) (d : ℝ)
    (ht : 0 < t) (ht' : t ≤ 3) (hl : 1 ≤ t*L) (hn : (N:ℝ) ≤ t*volume L) :
    |P ψ T (near d) (far d) - P ψ T (innerCut L d t) (outerCut L d t)| ≤ 36*cost ψ t := by
  have hk : Spectral.Symmetric (paired ψ T (cross d)) := paired_sym (cross_flip d) _ _
  have he := (raw_price hψ hs d).telescope hk zero_le_one ht hl hn ht' (subset_univ _)
  have hc (f : Site L → ℝ) : cut univ f = f := by funext k; simp [cut]
  rwa [level,level,shell_full L le_rfl,cross_rect,cross_rect,hc,hc,mul_one] at he

theorem trunc_price (hψ : State .hard N ψ) (hs : Solo T)
    (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hq : 0 < q) (hL : 1 ≤ q*L) (hn : (N:ℝ) ≤ q*volume L) (hq' : 100000000*q ≤ d^2)
    (hqt : q ≤ t) (ht : t ≤ 3)
    (j : ℕ) (hj : 3 ≤ 4^j*q) (hj' : 4^j*q ≤ 12) :
    |P ψ T (innerCut L d t) (outerCut L d t)| ≤
      faceCost ψ N j d q + 36*cost ψ t := by
  have he := price hψ hs hd hd' hq hL hn hq' j hj hj'
  have hh := radial_error hψ hs d (hq.trans_le hqt) ht
    (hL.trans (mul_le_mul_of_nonneg_right hqt (Nat.cast_nonneg _)))
    (hn.trans (mul_le_mul_of_nonneg_right hqt (volume_pos _).le))
  rw [abs_sub_comm] at hh
  linarith only [he,hh,abs_sub_abs_le_abs_sub
    (P ψ T (innerCut L d t) (outerCut L d t)) (P ψ T (near d) (far d))]

end Across
end Moat
