module

public import Moat.AcrossCharge

/-! # Comparing the crossed pair with the average on the largest available radius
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


def single (f : Site L → ℝ) : Unit → Site L → ℝ := fun _ => f

omit [NeZero L] in
theorem single_bound {f : Site L → ℝ} (hf : ∀ k, |f k| ≤ 1) (R : Finset (Site L)) :
    TotalBound R (single f) 1 := fun k _ => by rw [Fintype.sum_unique]; exact hf _

theorem single_drift (hd : 0 < d) (hd' : d ≤ 1) (_ht : 0 < t) (hz : Sized t Z)
    {f : Site L → ℝ} (hf : ∀ k, |f k| ≤ 1)
    (hl : ∀ k l, |f k-f l| ≤ |s k.2-s l.2|/d) (R : Finset (Site L)) :
    TotalBound R (drift Z (single f)) (4*cap d t) := by
  intro k _
  rw [Fintype.sum_unique]
  refine (average_error hz.1 (f k) (fun z => f (k+z))).trans ?_
  rw [div_le_iff₀ hz.1]
  refine (sum_le_card_nsmul _ _ (4*cap d t) ?_).trans_eq (by rw [nsmul_eq_mul,mul_comm])
  intro z hh
  rw [cap,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4),le_min_iff]
  constructor
  · linarith only [abs_sub (f k) (f (k+z)),hf k,hf (k+z)]
  refine (hl k (k+z)).trans ?_
  have he := (gap_s k (k+z)).trans ((gap_comm ..).trans_le (gap_tiny _ (hz.2.1 z hh)))
  field_simp
  linarith only [he,mul_le_of_le_one_right (abs_nonneg (s k.2 - s (k+z).2)) hd']

omit [NeZero L] in
theorem mask_drift (hz : 0 < (Z.card:ℝ)) (d : ℝ) :
    mask L d - smear Z (mask L d) =
      halfSum (tensor (drift Z (single (near d))) (single (far d)))
        (tensor (drift Z (single (far d))) (single (near d))) := by
  funext i j k q
  simp only [Pi.sub_apply,smear_value,mask,cross,halfSum,tensor,single,drift,avg,rank,
    ←sum_div,sum_add_distrib,←sum_mul,←mul_sum]
  field_simp
  ring

theorem mask_charge (hψ : State rep N ψ) (hm : Free M)
    (hd : 0 < d) (hd' : d ≤ 1) (ht : 0 < t)
    (hL : 1 ≤ t*L) (hn : (N:ℝ) ≤ t*volume L) (hz : Sized t Z) :
    Charged (bundle ψ M (mask L d - smear Z (mask L d))) ψ (shell L t)
      (fee L N d t (cap d t) 0) := by
  have ha := cap_nonneg d ht.le
  have hc (k : Site L) : |near d k| ≤ 1 := by
    rw [abs_of_nonneg (near_range ..).1]
    exact (near_range ..).2
  have hg (k : Site L) : |far d k| ≤ 1 := by
    rw [abs_of_nonneg (far_range ..).1]
    exact (far_range ..).2
  have h₁ := single_drift hd hd' ht hz hc (fun k l => shade_step hd ..) (shell L t)
  have h₂ := single_drift hd hd' ht hz hg (fun k l => by
    rw [far,far,sub_sub_sub_cancel_left,abs_sub_comm]
    exact (shade_step (by positivity : 0 < 8*d) _ _).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hd (by linarith))) (shell L t)
  rw [mask_drift hz.1]
  have he := (tensor_price hψ hm h₁ (single_bound hg _) (by positivity) zero_le_one).mean
    (tensor_price hψ hm h₂ (single_bound hc _) (by positivity) zero_le_one)
  refine (from_priced (by positivity) ht hL hn he).increase ?_
  simp only [fee,zero_mul,zero_div,add_zero]
  linarith only [mul_nonneg ha (mul_nonneg (sqrt_nonneg t) (sqrt_nonneg (volume L)))]

theorem near_charge (hψ : State rep N ψ) (hm : Free M)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (ht : 0 < t)
    (hL : 1 ≤ t*L) (hn : (N:ℝ) ≤ t*volume L) (hz : Padded t Z) :
    Charged (bundle ψ M (mask L d - smear Z (smearData L d))) ψ (shell L t)
      (fee L N d t (2*cap d t) 1) := by
  have hi := shift_bound hψ hm hd hd' ht hL ht le_rfl hz
    (mask L d - smearData L d) (fun _ hl _ hq => by
      rw [Fintype.sum_unique,Fintype.sum_unique]
      exact comparison hd (by linarith) ht.le (mem_shell.mp hl) (mem_shell.mp hq))
  rw [smear_sub] at hi
  exact ((mask_charge hψ hm hd (by linarith : d ≤ 1) ht hL hn hz.1).gap hi).increase
    (by rw [fee_add,zero_add,two_mul])

end Across
end Moat
