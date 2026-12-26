module

public import Moat.OctaveEnergy

/-! # Estimating the side occupation and omitted total momenta
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Octave
set_option exponentiation.threshold 2000
open Moat.Dual Moat.Spectral Moat.Aperture Moat.Side Moat.Seam Moat.Across

variable {L N j m : ℕ} [NeZero L] {ψ : Wave (Site L)} {x τ : ℝ}


open Moat.Opposite Moat.Screen

theorem fourth (h : Tiny x) : x^4 ≤ x^2 ∧ x^4 ≤ slope x := by
  have hp := h.1
  have h₀ := mul_le_mul_of_nonneg_left h.sq (sq_nonneg x)
  unfold slope
  constructor <;> linarith only [h₀,sq_nonneg x]

theorem loss_le (h : Tiny x) (he : Low ψ j x) (hn : (N:ℝ) = x^8*volume L) :
    Bridge.loss ψ N j (slope x) (start x) ≤ N/10^134 := by
  have hm := cost_le h he (fourth h).2
  have ht := he.tail h
  have hf := face_le h he hn
  have hs := shell_le h he
  have h₁ : slope x*start x*volume L = N/(64*10^320) := by
    rw [hn,slope,start];ring
  rw [Bridge.loss,arcCost,sqrt_slope h]
  linarith only [hm,ht,hf,hs,h₁,hn,Nat.cast_nonneg (α:=ℝ) N]

theorem missed_le (h : Tiny x) (he : Low ψ j x) (hn : (N:ℝ) = x^8*volume L)
    (hg : escaped ψ N (slope x) (start x) ≤ Bridge.loss ψ N j (slope x) (start x)) :
    missed ψ N (slope x) (start x) ≤ N/10^66 := by
  rw [missed]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,(mul_le_mul_of_nonneg_right (hg.trans (loss_le h he hn))
    (by positivity)).trans ?_⟩
  linarith only [sq_nonneg (N:ℝ)]

theorem annulus_le (h : Tiny x) (he : Low ψ j x) (hn : (N:ℝ) = x^8*volume L) :
    annulusCost ψ N j (x^2) (start x)/√(x^4) ≤ N/10^109 := by
  have hp := h.1
  have hv := volume_pos L
  have ha : √(N/x^2) = x^3*√(volume L) := by
    rw [sqrt_div (Nat.cast_nonneg _),sqrt_N hn,sqrt_sq hp.le]
    field_simp
  rw [annulusCost,seriesCost,ha,sqrt_N hn,sqrt_h h,
    show √(x^4) = x^2 by rw [show x^4=(x^2)^2 by ring,sqrt_sq (sq_nonneg _)],start]
  refine (div_le_div_of_nonneg_right
    (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left he.sqrt (by positivity)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he.base (by positivity))
        (by positivity))) (sq_nonneg _)).trans ?_
  rw [hn]
  field_simp
  ring_nf
  rw [sq_sqrt hv.le]
  linarith only [hv]

theorem omitted_le (h : Tiny x) (he : Low ψ j x) (hn : (N:ℝ) = x^8*volume L)
    (hg : escaped ψ N (slope x) (start x) ≤ Bridge.loss ψ N j (slope x) (start x)) :
    omitted ψ N j (slope x) (x^2) (start x) (x^4) ≤ N/10^63 := by
  rw [omitted,residualCost]
  linarith only [missed_le h he hn hg,annulus_le h he hn,toll_le h he hn,
    cost_le h he (fourth h).1,cost_le h he (le_of_eq (show x^4=(x^2)^2 by ring)),
    hn,Nat.cast_nonneg (α:=ℝ) N]

theorem norm_le (h : Tiny x) :
    testNorm (x^4) (x^4) (margin x) coupling ≤ 10^21 := by
  have hp := h.1
  rw [testNorm,margin,coupling,show 192*x^4*x^4*4000000/(x^8/10^12) =
    192*4000000*10^12 by field_simp]
  apply le_sub_iff_add_le'.mp
  exact sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

theorem fee_le (h : Tiny x) (he : Low ψ j x) (hn : (N:ℝ) = x^8*volume L)
    (hg : escaped ψ N (slope x) (start x) ≤ Bridge.loss ψ N j (slope x) (start x)) :
    Bridge.fee ψ N j (slope x) (x^2) (start x) (x^4) (x^4) (margin x) coupling ≤
      N/100 := by
  have hs : Bridge.shellCost ψ N (slope x) (x^2) (start x) (x^4) ≤ N/10^64 := by
    rw [Bridge.shellCost]
    linarith only [missed_le h he hn hg,toll_le h he hn,cost_le h he le_rfl,
      hn,Nat.cast_nonneg (α:=ℝ) N]
  have hv : √(6*N*(kinetic ψ/(start x)^2)) ≤ N/10^129 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,(mul_le_mul_of_nonneg_left (he.tail h) (by positivity)).trans ?_⟩
    rw [←hn]
    linarith only [sq_nonneg (N:ℝ)]
  have ht := (mul_le_mul_of_nonneg_left hs
    (mul_pos (by norm_num) (testNorm_pos ..)).le).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_le h)
        (by norm_num : (0:ℝ) ≤ 4)) (by positivity))
  rw [Bridge.fee,show 44*margin x*volume L=44*N/10^12 by rw [margin,hn];ring]
  refine (add_le_add
    (add_le_add (add_le_add (add_le_add ht le_rfl) le_rfl)
      (mul_le_mul_of_nonneg_left (omitted_le h he hn hg) (by norm_num)))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num))
      (sq_nonneg _))).trans ?_
  rw [coupling]
  ring_nf
  linarith only [Nat.cast_nonneg (α:=ℝ) N]

end Octave
end Moat
