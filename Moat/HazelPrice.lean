module

public import Moat.HazelSource
public import Moat.StemCost

/-! # A charge for nonzero total momentum before all window cutoffs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Hazel
open Moat.Chords Moat.Mirror Moat.Skein
variable {L : ℕ} [NeZero L] {I J E : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {w s t a b c d B : ℝ} {k p P : Site L} {χ f μ : Site L → ℝ}
  {H : J → Site L → ℝ} {T : Skein.Input L J E}
local notation "𝑉" => volume L
local notation "𝒈" => (fun k : Site L => g (momentum k))


open Moat.Spectral
def raw (H : J → Site L → ℝ) (T : Skein.Input L J E) (k p : Site L) :=
  fourier (Stem.blend H T k) (k+p)

def gap (w : ℝ) (H : J → Site L → ℝ) (T : Skein.Input L J E) :=
  ∑ k, ∑ p, ‖bias (𝒈 k) (𝒈 p) (raw H T k p) (raw H T p k)‖^2/den w (𝒈 k) (𝒈 p)

theorem gap_nonneg (hw : 0 < w) (H : J → Site L → ℝ) (T : Skein.Input L J E) :
    0 ≤ gap w H T :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (den_pos hw ..).le

theorem total (hw : 0 < w) (H : J → Site L → ℝ) (T : Skein.Input L J E) :
    (∑ k, ∑ p, ‖changeOrder w (raw H T) k p‖^2) + gap w H T/2 ≤
    ∑ k, ∑ p, ‖raw H T k p‖^2 := by
  have ht := sum_le_sum (s:=univ) fun k _ => sum_le_sum (s:=univ) fun p _ =>
    pair hw (𝒈 k) (𝒈 p) (raw H T k p) (raw H T p k)
  change (∑ k, ∑ p, (‖changeOrder w (raw H T) k p‖^2 +
    ‖changeOrder w (raw H T) p k‖^2 + _)) ≤ _ at ht
  simp only [sum_add_distrib] at ht
  rw [sum_comm (f:=fun k p => ‖changeOrder w (raw H T) p k‖^2),
    sum_comm (f:=fun k p => ‖raw H T p k‖^2)] at ht
  unfold gap
  linarith only [ht]

theorem point (ha : 0 ≤ a) (hχ : ∀ p, |χ p| ≤ 1) (hf : ∀ p, |f p| ≤ 1)
    (hc : ∀ k, f k ≠ 0 → height k ≤ c) (w : ℝ) (H : J → Site L → ℝ)
    (T : Skein.Input L J E) (k p : Site L) :
    (1+a*height k^2)*‖test w χ f H T k p‖^2 ≤
      (1+a*c^2)/𝑉*‖changeOrder w (raw H T) k p‖^2 := by
  have hv := volume_pos L
  rw [ordered,changeOrder,raw,raw,add_comm p k,norm_smul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,div_pow,mul_pow,mul_pow,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [←mul_div_assoc,← volume]
  apply div_le_div_of_nonneg_right _ hv.le
  by_cases hk : f k = 0
  · simp only [hk,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul]
    positivity
  have h : height k^2 ≤ c^2 := pow_le_pow_left₀ (abs_nonneg _) (hc k hk) _
  have hl : χ (k+p)^2 * f k^2 * f p^2 ≤ 1 := by
    calc
      χ (k+p)^2 * f k^2 * f p^2 ≤ (1:ℝ)*1*1 := by
        gcongr <;> apply Stem.flat <;> first | apply hχ | apply hf
      _ = 1 := by ring
  exact (mul_le_of_le_one_right (by positivity) hl).trans (by gcongr)

theorem price (ha : 0 ≤ a) (hw : 0 < w) (hχ : ∀ p, |χ p| ≤ 1) (hf : ∀ p, |f p| ≤ 1)
    (hc : ∀ k, f k ≠ 0 → height k ≤ c) (H : J → Site L → ℝ)
    (T : Skein.Input L J E) :
    Skein.directPrice a (test w χ f H T) + (1+a*c^2)/𝑉*(gap w H T/2) ≤
      (1+a*c^2)/𝑉 * ∑ k, ∑ y, ‖Stem.blend H T k y‖^2 := by
  have hv := volume_pos L
  have he := sum_le_sum (s:=univ) fun k _ => sum_le_sum (s:=univ) fun p _ =>
    point ha hχ hf hc w H T k p
  simp only [← mul_sum] at he
  have hh (k : Site L) : ∑ p, ‖raw H T k p‖^2 = ∑ y, ‖Stem.blend H T k y‖^2 := by
    unfold raw
    conv => rhs;rw [←parseval]
    exact Equiv.sum_comp (Equiv.addLeft k) (fun p => ‖fourier (Stem.blend H T k) p‖^2)
  have h₁ := total hw H T
  simp only [hh] at h₁
  unfold Skein.directPrice
  simp only [← mul_sum]
  refine (add_le_add he le_rfl).trans ?_
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left h₁ (by positivity)

end Hazel
end Moat
