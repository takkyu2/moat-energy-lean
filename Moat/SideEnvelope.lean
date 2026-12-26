module

public import Moat.SideLocality
public import Moat.LorentzCount

/-! # An integrable error envelope depending on the angular distance
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Side
open Moat.Chords Moat.Window
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {t σ d u v : ℝ}

def factor (d t : ℝ) :=
  if 100000000*t ≤ d^2 then √d else 1

def weight (d t : ℝ) (k q : Site L) :=
  if 100000000*t ≤ d^2 then d * inverseBand d (s q.2) k else 1

def cap (d t : ℝ) := min 1 (t/d^2)

omit [NeZero L] in
theorem weight_nonneg (hd : 0 < d) (t : ℝ) (k q : Site L) :
    0 ≤ weight d t k q := by
  unfold weight
  split
  · exact mul_nonneg hd.le (ib_pos hd ..)
  exact zero_le_one

omit [NeZero L] in
theorem weight_le (hd : 0 < d) (t : ℝ) (k q : Site L) :
    weight d t k q ≤ 1 := by
  unfold weight inverseBand
  split
  · split
    · rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith [abs_nonneg (s k.2 - s q.2)]
    simp
  exact le_rfl

omit [NeZero L] in
theorem factor_pos (hd : 0 < d) (t : ℝ) : 0 < factor d t := by
  unfold factor
  split <;> positivity

omit [NeZero L] in
theorem cap_nonneg (d : ℝ) (ht : 0 ≤ t) : 0 ≤ cap d t := by
  unfold cap
  positivity

omit [NeZero L] in
theorem cap_mono (d : ℝ) {r : ℝ} (hr : r ≤ t) : cap d r ≤ cap d t :=
  min_le_min le_rfl (div_le_div_of_nonneg_right hr (sq_nonneg _))

omit [NeZero L] in
theorem weighted_rate (hd : 0 < d)
    (hc : 100000000*t ≤ d^2 → Close d u v k l) :
    rate d u v ≤ (16000000/d^2) * weight d t k l := by
  have hx : d ≤ span d u v := le_add_of_nonneg_right (abs_nonneg _)
  have hs := hd.trans_le hx
  unfold rate weight
  split
  · rename_i h
    rw [inverseBand,ite_eq_left (hc h).1]
    field_simp
    linarith only [(hc h).2]
  rw [mul_one]
  field_simp
  linarith only [hx,hd]

theorem weight_sum (hd : 0 < d) (hd' : d ≤ 1/1000) (ht : 0 < t)
    (hL : 1 ≤ t*L) (q : Site L) :
    ∑ k ∈ shell L (3*t), weight d t k q ^ 2 ≤ 400*t*volume L * (factor d t)^2 := by
  have hv := volume_pos L
  have hl : 1 ≤ 3*t*L := by linarith
  by_cases hh : 100000000*t ≤ d^2
  · simp only [factor,weight,ite_eq_left hh,mul_pow,←mul_sum,sq_sqrt hd.le]
    have hr : 3*t ≤ d := by nlinarith
    have he := band_sum (s q.2) (by positivity : 0 < 3*t) (by linarith) hl hr
    refine (mul_le_mul_of_nonneg_left he (sq_nonneg d)).trans ?_
    field_simp
    norm_num
  simp only [factor,weight,ite_eq_right hh,one_pow,sum_const,nsmul_eq_mul,mul_one]
  linarith only [shell_card (by positivity : 0 ≤ 3*t) hl,mul_pos ht hv]

end Side
end Moat
