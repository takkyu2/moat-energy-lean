module

public import Moat.OctaveScales

/-! # Controlling the energy factors at all relevant shell widths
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


def Low (ψ : Wave (Site L)) (j : ℕ) (x : ℝ) :=
  ((j:ℝ)+1)^2*((√j+1)*√(kinetic ψ)) ≤ x^10*√(volume L)/10^450

theorem low_of_energy (h : Tiny x)
    (he : kinetic ψ ≤ x^20*volume L/(10^920*((j:ℝ)+1)^5)) : Low ψ j x := by
  have hv := volume_pos L
  have hk := kinetic_nonneg ψ
  have hx := h.1
  have h₀ : (√j + 1)^2 ≤ 2*((j:ℝ)+1) := by
    nlinarith only [sq_sqrt (Nat.cast_nonneg (α:=ℝ) j),sq_nonneg (√j-1)]
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ x^10*√(volume L)/10^450)
  rw [mul_pow,mul_pow,sq_sqrt hk,div_pow,mul_pow,sq_sqrt hv.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h₀ he hk (by positivity))
    (sq_nonneg _)).trans ?_
  field_simp
  norm_num

theorem Low.weak (he : Low ψ j x) :
    ((j:ℝ)+1)^2*√(kinetic ψ) ≤ x^10*√(volume L)/10^450 := by
  refine le_trans ?_ he
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (sqrt_nonneg _) (by linarith only [sqrt_nonneg (j:ℝ)]))
    (sq_nonneg _)

theorem Low.linear (he : Low ψ j x) :
    ((j:ℝ)+1)*√(kinetic ψ) ≤ x^10*√(volume L)/10^450 := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)) he.weak
  exact le_self_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j]) (by norm_num)

theorem Low.base (he : Low ψ j x) :
    √(kinetic ψ) ≤ x^10*√(volume L)/10^450 :=
  (le_mul_of_one_le_left (sqrt_nonneg _) (by linarith only [Nat.cast_nonneg (α:=ℝ) j])).trans
    he.linear

theorem Low.sqrt (he : Low ψ j x) :
    √j*√(kinetic ψ) ≤ x^10*√(volume L)/10^450 := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)) he.linear
  nlinarith only [sq_nonneg (√j-1),sq_sqrt (Nat.cast_nonneg (α:=ℝ) j),
    Nat.cast_nonneg (α:=ℝ) j]

omit [NeZero L] in
theorem sqrt_N (hn : (N:ℝ) = x^8*volume L) :
    √N = x^4*√(volume L) := by
  rw [hn,show x^8 = (x^4)^2 by ring,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity : 0 ≤ x^4)]

theorem sqrt_h (h : Tiny x) : √(start x) = x^3/10^160 := by
  have := h.1
  rw [show start x = (x^3/10^160)^2 by unfold start; ring,sqrt_sq (by positivity)]

theorem sqrt_slope (h : Tiny x) : √(slope x) = x/8 := by
  have := h.1
  rw [show slope x = (x/8)^2 by unfold slope; ring,sqrt_sq (by positivity)]

theorem Low.tail (he : Low ψ j x) (h : Tiny x) :
    kinetic ψ/(start x)^2 ≤ x^8*volume L/10^260 := by
  have hv := volume_pos L
  have hp := h.1
  have ht := pow_le_pow_left₀ (sqrt_nonneg _) he.base 2
  rw [sq_sqrt (kinetic_nonneg _),div_pow,mul_pow,sq_sqrt hv.le] at ht
  refine (div_le_div_of_nonneg_right ht (sq_nonneg (start x))).trans_eq ?_
  unfold start
  field_simp

theorem cost_le (h : Tiny x) (he : Low ψ j x) {t : ℝ} (ht : x^4 ≤ t) :
    cost ψ t ≤ x^8*volume L/10^450 := by
  have hv := volume_pos L
  have hp := h.1
  refine (sqrt_le_sqrt (div_le_div_of_nonneg_left
    (mul_nonneg hv.le (kinetic_nonneg ψ)) (by positivity) ht)).trans ?_
  rw [sqrt_div (mul_nonneg hv.le (kinetic_nonneg ψ)),sqrt_mul hv.le,
    show x^4 = (x^2)^2 by ring,sqrt_sq (sq_nonneg _)]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he.base (sqrt_nonneg _)) (sq_nonneg x)).trans_eq ?_
  field_simp
  ring_nf
  rw [sq_sqrt hv.le]

theorem shell_le (h : Tiny x) (he : Low ψ j x) :
    x*cost ψ (start x) ≤ x^8*volume L/10^290 := by
  have hv := volume_pos L
  have hp := h.1
  rw [cost,sqrt_div (mul_nonneg hv.le (kinetic_nonneg ψ)),sqrt_mul hv.le,sqrt_h h]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he.base (sqrt_nonneg _)) (by positivity)) hp.le).trans_eq ?_
  field_simp
  ring_nf
  rw [sq_sqrt hv.le]

theorem toll_le (h : Tiny x) (he : Low ψ j x) (hn : (N:ℝ) = x^8*volume L) :
    toll ψ N (x^2) (start x) ≤ N/10^129 := by
  have hp := h.1
  have hv := volume_pos L
  have he₁ : √(kinetic ψ*N)/start x ≤ x^8*volume L/10^130 := by
    rw [sqrt_mul (kinetic_nonneg _),sqrt_N hn]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      he.base (by positivity)) h.start_pos.le).trans_eq ?_
    unfold start
    field_simp
    ring_nf
    rw [sq_sqrt hv.le]
  rw [toll,sqrt_sq hp.le]
  linarith only [shell_le h he,he₁,hn,Nat.cast_nonneg (α:=ℝ) N]

theorem face_le (h : Tiny x) (he : Low ψ j x) (hn : (N:ℝ) = x^8*volume L) :
    faceCost ψ N j (slope x) (start x) ≤ N/10^138 := by
  have hp := h.1
  have hv := volume_pos L
  have e₁ :
      start x/(slope x)^2 * √(volume L) + √(slope x)*√N/(slope x)^2 ≤
        1000*x*√(volume L) := by
    rw [sqrt_N hn,sqrt_slope h,start,slope]
    field_simp
    linarith only [h.one]
  have e₂ :
      (12/slope x)*√(volume L) +
        (4*√(slope x)/√(start x)+600000000*(j+1:ℝ)/slope x)*(√N/(slope x)^2)
        ≤ 10^165*((j:ℝ)+1)*√(volume L)/x^2 := by
    rw [sqrt_N hn,sqrt_slope h,sqrt_h h,slope]
    field_simp
    linarith only [Nat.cast_nonneg (α:=ℝ) j]
  rw [faceCost]
  refine (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e₁ (by positivity))
      (sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e₂ (by norm_num))
      (sqrt_nonneg _))).trans ?_
  rw [sqrt_N hn,sqrt_h h,hn]
  have ht := mul_le_mul_of_nonneg_right he.linear (sqrt_nonneg (volume L))
  rw [div_mul_eq_mul_div,mul_assoc (x^10),←sq,sq_sqrt hv.le] at ht
  field_simp
  ring_nf
  rw [sq_sqrt hv.le]
  linarith only [ht,show 0 ≤ x^10*volume L by positivity]

end Octave
end Moat
