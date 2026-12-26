module

public import Moat.ScatterProbability

/-! # Discrete horizontal envelope and control of quadratic moments
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Scatter
open Moat.Atlas Moat.Weave
variable {B : ℕ} [NeZero B] {p k : Site B} {i j : ZMod B}
    {r K δ C ε U h D x y a b u : ℝ}

def envelope (h : ℝ) (i : ZMod B) :=
  4/volume B * outer B h (i - (Duet.tip B).1)

omit [NeZero B] in
theorem envelope_pos (h : ℝ) (i : ZMod B) : 0 ≤ envelope h i := by
  unfold envelope outer volume
  split <;> positivity

theorem envelope_sum (hh : step B ≤ h) :
    ∑ i : ZMod B, envelope h i ≤ 10/((B:ℝ)*h) := by
  have hp := (step_pos B).trans_le hh
  have hb : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos B
  have he := outer_sum hh
  have hs : ∑ i : ZMod B, outer B h (i-(Duet.tip B).1) = ∑ i : ZMod B, outer B h i :=
    Equiv.sum_comp (Equiv.subRight (Duet.tip B).1) _
  simp only [envelope,←mul_sum,hs,volume]
  rw [step] at he
  field_simp at he ⊢
  linarith

theorem moment_bound {w v : Site B → ℝ} (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1)
    (he : ∀ i, v i ≠ 0 → volume B * (w i * v i) ≤ a) : moment w v ≤ a := by
  rw [moment,mul_sum]
  refine (sum_le_sum (g := fun i => a*v i) fun i _ => ?_).trans_eq (by rw [←mul_sum,hs,mul_one])
  by_cases h : v i = 0
  · simp [h]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (he i h) (hv i))

namespace Range
variable (s : Range B r K δ C ε U h D)
include s

omit s in
theorem horiz_bound (he : prob C U h D p k ≠ 0) : h ≤ |horiz k| :=
  (allowed_of_ne he).1

theorem head_lower (he : prob C U h D p k ≠ 0) :
    horiz k ^ 2 / 4 ≤ toll (Duet.tip B) Weave.dispersion p k := by
  obtain ⟨_,hi,hj,_⟩ := allowed_of_ne he
  have hu := s.lower p hi hj
  rw [price,at_head] at hu
  exact hu

theorem point (hz : volume B ≤ total C U h D p) (he : prob C U h D p k ≠ 0) :
    volume B * prob C U h D p k * (horiz k)^2 ≤ 4 := by
  have hn := prob_nonneg C U h D p k
  have hp := (volume_pos B).trans_le hz
  have hy := prob_cost C U h D p k
  have hx : toll (Duet.tip B) Weave.dispersion p k * prob C U h D p k = 1/total C U h D p := by
    apply mul_right_cancel₀ he
    rw [mul_assoc,←sq,hy,one_div,inv_mul_eq_div]
  have hv := mul_le_mul_of_nonneg_right (s.head_lower he) hn
  have hw := mul_le_mul_of_nonneg_left (hv.trans_eq hx) (volume_pos B).le
  rw [←mul_div_assoc,mul_one] at hw
  linarith only [hw.trans ((div_le_one hp).mpr hz)]

theorem ceiling (hz : volume B ≤ total C U h D p) (k : Site B) :
    prob C U h D p k ≤ envelope h k.1 := by
  by_cases hn : prob C U h D p k = 0
  · rw [hn];exact envelope_pos ..
  have hh := horiz_bound hn
  have hx := sq_pos_of_ne_zero (abs_pos.mp (s.hpos.trans_le hh))
  have hv := volume_pos B
  change _ ≤ 4/volume B * (if h ≤ |horiz k| then 1/(horiz k)^2 else 0)
  rw [ite_eq_left hh,div_mul_div_comm,mul_one,le_div_iff₀ (mul_pos hv hx)]
  linarith only [s.point hz hn]

theorem mass (hz : volume B ≤ total C U h D p) :
    moment (fun _ => 1) (prob C U h D p) ≤ 4/h^2 := by
  refine moment_bound (prob_nonneg C U h D p) (prob_sum ((volume_pos B).trans_le hz)) fun k hk => ?_
  have hw := pow_le_pow_left₀ s.hpos.le (horiz_bound hk) 2
  rw [sq_abs] at hw
  rw [one_mul,le_div_iff₀ (sq_pos_of_pos s.hpos)]
  exact (mul_le_mul_of_nonneg_left hw (mul_nonneg (volume_pos B).le (prob_nonneg ..))).trans
    (s.point hz hk)

theorem height_moment (hz : volume B ≤ total C U h D p) :
    moment (height C) (prob C U h D p) ≤ 4*(6+(2+C)^2) := by
  refine moment_bound (prob_nonneg C U h D p) (prob_sum ((volume_pos B).trans_le hz)) fun k hk => ?_
  rw [height]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (s.point hz hk) (by positivity))

end Range
end Scatter
end Moat
