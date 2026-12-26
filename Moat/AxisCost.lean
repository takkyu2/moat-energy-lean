module

public import Moat.AngularMass
public import Moat.Response

/-! # Concentrating the on-site test on the two small end regions
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spectral
open Moat.Dual

variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Fintype J]

variable {δ d s t r : ℝ} {N : ℕ} {ψ : Wave (Site L)} {χ : Site L → Wave (Site L)}

theorem move_estimate (h : State .hard N ψ) (hc : Moat.Test ψ χ)
    (hr : 0 < r) (hL : 1 ≤ r * L) (hn : (N : ℝ) ≤ r * volume L)
    {S : Finset (Site L)} (hs : S ⊆ shell L r) (T : Finset (Site L)) :
    |Moat.transfer ψ χ S T| ≤ 9 * √(r * volume L * occ ψ T) := by
  unfold Moat.transfer
  refine (abs_sum_le_sum_abs ..).trans <| le_trans ?_ <|
    (sum_le_sum (s := univ) (fun x _ =>
      norm_inner_le_norm (𝕜 := ℂ) (raise (kernel S x) (χ x)) (band T x ψ))).trans ?_
  · exact sum_le_sum fun _ _ => Complex.abs_re_le_norm _
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  have he : 0 ≤ r * volume L := mul_nonneg hr.le (volume_pos _).le
  have hh := (Nat.cast_le.mpr (card_le_card hs) : (S.card:ℝ) ≤ _).trans (shell_card hr.le hL)
  have ha := (hc.creation h S).trans (show 2*(N:ℝ) + 8*S.card ≤ 9^2*(r*volume L)
    by linarith only [he,hh,hn])
  rw [band_mass]
  refine (mul_le_mul_of_nonneg_right (sqrt_le_sqrt ha) (sqrt_nonneg _)).trans_eq ?_
  rw [sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ) ≤ 9),mul_assoc,←sqrt_mul he]
  rfl

theorem test_edges (h : State .hard N ψ) (hr : 0 < r)
    (hL : 1 ≤ r * L) (hn : (N : ℝ) ≤ r * volume L)
    {S : Finset (Site L)} (hs : S ⊆ shell L r)
    {A : ℝ} (ha : occ ψ (shell L r \ S) ≤ A) :
    (N:ℝ) ≤ S.card + kinetic ψ/r^2 + 80*cost ψ r + A + 18*√(r*volume L*A) := by
  have hv := volume_pos L
  obtain ⟨χ,hc,ht⟩ := find_test h S
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (3/r) (by norm_num : (1:ℝ) < 4)
  have htot := hc.at_total
  rw [h.fits.no_pairs,mul_zero,sqrt_zero] at htot
  have ht' := hc.telescope h j hr hL (by linarith [mul_pos hr hv]) ((div_lt_iff₀ hr).mp hj).le
  have he := signal_step ψ χ hs
  have hh {B : Finset (Site L)} (hb : B ⊆ shell L r) :
      |Moat.transfer ψ χ B (shell L r \ S)| ≤ 9*√(r*volume L*A) :=
    (move_estimate h hc hr hL hn hb _).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left ha (by positivity))) (by norm_num))
  have hm := shell_loss h hr
  rw [band_mass] at ht hm
  rw [←sum_sdiff hs] at hm
  unfold occ at ha
  unfold cost
  linarith only [ht,htot,ht',hm,he,ha,(abs_le.mp (hh hs)).1,(abs_le.mp (hh (subset_refl _))).1]

theorem axis_inequality (h : State .hard N ψ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 0 < d) (hd' : 3*d ≤ δ)
    (hr : 0 < r) (hrs : r ≤ s) (hsd : s ≤ d) (hL : 1 ≤ r * L)
    (hn : (N : ℝ) ≤ r * volume L) (hst : s ≤ t) (ht' : 100*(3*t) ≤ δ^7)
    {A : ℝ} (ha : 2 * zoneCost ψ N s t δ d ≤ A) :
    (N:ℝ) ≤ 96*√δ*r*volume L + kinetic ψ/r^2 + 80*cost ψ r + A + 18*√(r*volume L*A) := by
  have he := test_edges h hr hL hn (edges_subset L δ r)
    ((outside_edges h hδ hδ' hd hd' hr hrs hsd hL hn hst ht').trans ha)
  have hr' : r ≤ 1/4 := by
    linarith only [hrs,hst,(Chords.small_errors hδ hδ' (by linarith : 0 ≤ 3*t) ht').1,hδ']
  linarith only [he,edges_card hδ' hr hr' (by linarith : r ≤ δ) hL]

end Spectral
end Moat
