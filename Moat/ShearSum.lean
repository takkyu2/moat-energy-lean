module

public import Moat.Shear
public import Moat.ShearRoot

/-! # A finite, uniform logarithmic estimate for an oblique quadratic form
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Shear
open Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L}
    {x y a b c d t e δ u v : ℝ}


theorem horizontal (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1)
    (hs : step L ≤ e*δ) :
    step L * ∑ i : ZMod L, axis δ (node i) ≤ (1+2*e)*(2*log (11/δ)) := by
  have h := mul_le_mul_of_nonneg_left (axis_bound hδ hδ') (by positivity : 0 ≤ 1+2*e)
  rw [←integral_const_mul] at h
  refine le_trans (upper ((axis_int hδ).1.const_mul _)
    (fun x => mul_nonneg (by positivity) (Set.indicator_nonneg
      (fun _ _ => by unfold axis; positivity) _)) ?_) h
  intro i x hx
  rw [cell_cap ((hs.trans (mul_le_of_le_one_left hδ.le he')).trans hδ') hx,axis,axis,
    ←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  exact (quadratic hδ he he' le_rfl ((drift hx).trans hs)).trans
    (mul_le_mul_of_nonneg_right (by nlinarith : 1+2*e ≤ (1+2*e)^2) (by positivity))

def model (δ a b : ℝ) (q : Site L) :=
  line (node q.1 ^ 2 + δ^2) (a * node q.1) b (node q.2)

omit [NeZero L] in
theorem model_nonneg (δ a b : ℝ) (q : Site L) :
    0 ≤ model δ a b q := by unfold model line; positivity

theorem sum_model (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1)
    (hs : step L ≤ e*δ) (a : ℝ) (hb : b ≠ 0) (hb' : |b| ≤ 1) :
    step L ^ 2 * ∑ q : Site L, model δ a b q ≤
      (1+2*e)^2 * (π/|b|) * (2*log (11/δ)) := by
  have ht := step_pos L
  rw [Fintype.sum_prod_type,sq (step L),mul_assoc]
  calc
    _ ≤ step L * ∑ i : ZMod L, ((1+2*e)*(π/|b|)) * axis δ (node i) := by
      apply mul_le_mul_of_nonneg_left _ ht.le
      rw [mul_sum]
      refine sum_le_sum fun i _ => (vertical hδ he he' (le_add_of_nonneg_left
        (sq_nonneg (node i))) hs (a*node i) hb hb').trans_eq ?_
      rw [axis]
      ring
    _ ≤ _ := by
      rw [←mul_sum,mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (horizontal hδ hδ' he he' hs)
        (by positivity)).trans_eq (by ring)

theorem normalized (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1)
    (hs : step L ≤ e*δ) (a : ℝ) (hb : b ≠ 0) (hb' : |b| ≤ 1) :
    (∑ q : Site L, model δ a b q) / Moat.volume L ≤
      (1+2*e)^2 * log (11/δ) / (2*π*|b|) := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  have h := sum_model hδ hδ' he he' hs a hb hb'
  rw [step] at h
  rw [Moat.volume]
  have hp := abs_pos.mpr hb
  field_simp at h ⊢
  linarith only [h]

end Shear
end Moat
