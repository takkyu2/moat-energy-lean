module

public import Moat.CrestGeometric

/-! # The hard-core trace bound with no dependence on the number of annuli
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Crest
open Moat.Chords Moat.Side Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v D : ℝ}
open Moat.Spectral Moat.Localized Moat.Dual
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R : Finset (Site L)}
    {a b c e r h : ℝ}
variable {M : Family L (CenterIndex d) (CenterIndex d)}
def increment (ψ : Wave (Site L)) (N j : ℕ) (d h : ℝ) :=
  320000000000000000 *
    (partialCap d h j/√(4^j*h)*√(volume L) +
     ((j+1:ℝ)*gain d (4^j*h)/√(4^j*h))*(√N/d^2))*√(kinetic ψ)

def faceCost (ψ : Wave (Site L)) (N : ℕ) (d h : ℝ) :=
  40000000000000000*√h*((h/d^2)*√(volume L)+√d*√N/d^2)*√N +
  320000000000000000 *
    ((12/d)*√(volume L) +
     (4*√d/√h+200000/√√h)*(√N/d^2))*√(kinetic ψ)

theorem increment_pos (ψ : Wave (Site L)) (N j : ℕ) (hd : 0 < d) (hh : 0 < h) :
    0 ≤ increment ψ N j d h := by
  have hp := (cap_nonneg d (by positivity : 0 ≤ 4^j*h)).trans (partialCap_last d hh j)
  have hf := gain_good hd (4^j*h)
  unfold increment
  positivity

theorem increment_eq (ψ : Wave (Site L)) (N j : ℕ) (d : ℝ) (hh : 0 < h) :
    2*charge L N d (4^(j+1)*h) (4*partialCap d h (j+1)) (4*((j+1:ℕ)+1:ℝ)) *
      (√(kinetic ψ)/(4^j*h)) = increment ψ N (j+1) d h := by
  rw [charge,increment]
  have hp : 0 < 4^j*h := by positivity
  have hq : 0 < 4^(j+1)*h := by positivity
  have hx := sqrt_pos.mpr hq
  have he : √(4^(j+1)*h)/(4^j*h) = 4/√(4^(j+1)*h) := by
    rw [div_eq_div_iff hp.ne' hx.ne',←sq,sq_sqrt hq.le,pow_succ']
    ring
  linear_combination
    80000000000000000*(partialCap d h (j+1)*√(volume L)+
     ((j+1:ℕ)+1:ℝ)*gain d (4^(j+1)*h)*√N/d^2)*√(kinetic ψ)*he

theorem cost_sum (ψ : Wave (Site L)) (N j : ℕ) (hd : 0 < d) (hh : 0 < h)
    (hd' : d ≤ 1/1000) (hh' : 100000000*h ≤ d^2) :
    charge L N d h (4*partialCap d h 0) (4*(↑(0:ℕ)+1))*√N +
    ∑ i ∈ range (j+1), increment ψ N i d h ≤ faceCost ψ N d h := by
  unfold faceCost
  apply add_le_add
  · simp only [charge,partialCap,Nat.cast_zero,pow_zero,one_mul,zero_add,sum_range_one,
      gain_start hd hd' hh hh']
    refine le_trans (b:=40000000000000000*√h*(cap d h*√(volume L)+√d*√N/d^2)*√N)
      (by exact le_of_eq (by ring)) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right (min_le_right ..) (sqrt_nonneg _)) le_rfl)
      (by positivity)) (sqrt_nonneg _)
  unfold increment
  rw [←sum_mul,←mul_sum,sum_add_distrib,←sum_mul,←sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right (partialSeries hd hh j) (sqrt_nonneg _))
     (mul_le_mul_of_nonneg_right (series hd hd' hh j) (by positivity))) (by positivity))
    (sqrt_nonneg _)

theorem residual_bound (hψ : State rep N ψ) (hm : Free M)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (hσ : σ^2 = 1)
    (hh : 0 < h) (hL : 1 ≤ h*L) (hn : (N:ℝ) ≤ h*volume L) (hz : Padded h Z)
    (j : ℕ) (hj : 4^j*h ≤ 12) :
    |level (residual ψ M σ Z) (4^j*h)| ≤
      charge L N d h (4*partialCap d h 0) (4*(↑(0:ℕ)+1))*√N +
      ∑ i ∈ range (j+1), increment ψ N i d h := by
  induction j with
  | zero =>
    have he := nested_charge hψ hm hd hd' hσ hh hL hn hz 0 hj
    rw [pow_zero,one_mul] at he ⊢
    have hp := (cap_nonneg d (by positivity : 0 ≤ 4^0*h)).trans (partialCap_last d hh 0)
    refine (he _ _ (subset_refl _) (subset_refl _)).trans (le_add_of_le_of_nonneg ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (occ_le hψ _))
        (charge_nonneg L N hd h (by positivity) (by positivity))
    exact sum_nonneg fun i _ => increment_pos ψ N i hd hh
  | succ j ih =>
    have ht : 0 < 4^j*h := by positivity
    have he := nested_charge hψ hm hd hd' hσ hh hL hn hz (j+1) hj
    have hp := (cap_nonneg d (by positivity : 0 ≤ 4^(j+1)*h)).trans (partialCap_last d hh (j+1))
    rw [pow_succ',mul_assoc] at he hj ⊢
    have hs := he.step (residual_sym ψ M σ Z)
      (charge_nonneg L N hd _ (by positivity) (by positivity)) ht
    have hi := increment_eq ψ N j d hh
    rw [pow_succ',mul_assoc (4:ℝ) (4^j) h] at hi
    rw [hi] at hs
    rw [sum_range_succ _ (j+1),←add_assoc]
    rw [add_comm]
    exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans hs)).trans
      (add_le_add le_rfl (ih (by linarith)))

theorem full_trace (hψ : State .hard N ψ) (hm : Free M)
    (hd : 0 < d) (hd' : d ≤ 1/1000) (hσ : σ^2 = 1)
    (hh : 0 < h) (hL : 1 ≤ h*L) (hn : (N:ℝ) ≤ h*volume L) (hh' : 100000000*h ≤ d^2)
    (j : ℕ) (hj : 3 ≤ 4^j*h) (hj' : 4^j*h ≤ 12) :
    tracePair ψ M (beams L σ d (4^j*h)) (beams L σ d (4^j*h)) ≤ faceCost ψ N d h := by
  have h₀ : h ≤ 4^j*h := le_mul_of_one_le_left hh.le (one_le_pow₀ (by norm_num))
  obtain ⟨Z,hz⟩ := padded_exists (L:=L) hh (h₀.trans hj')
  have he := (abs_le.mp ((residual_bound hψ hm hd hd' hσ hh hL hn hz j hj').trans
    (cost_sum ψ N j hd hh hd' hh'))).2
  rw [level,shell_full L hj,residual_full hψ,model_rect] at he
  unfold beams
  rw [shell_full L hj]
  exact he

end Crest
end Moat
