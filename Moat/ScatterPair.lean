module

public import Moat.ScatterSupport

/-! # Inverse weight for the low momentum with an explicit denominator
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

variable {w L t m I : ℝ}

def weight (δ U w : ℝ) (p : Site B) :=
  if Low δ U p then w^2 / (Duet.band p ^ 2 + w^2 * (4*π*jac p)) else 0

def ceiling (δ : ℝ) := 1/(4*π*δ)

omit [NeZero B] in
theorem positive (δ U w : ℝ) (p : Site B) : 0 ≤ weight δ U w p := by
  have := jac_nonneg p
  unfold weight
  split <;> positivity

omit [NeZero B] in
theorem support (hp : weight δ U w p ≠ 0) : Low δ U p := by
  by_contra hn
  exact hp (by rw [weight,ite_eq_right hn])

theorem even (hB : 2 ∣ B) (δ U w : ℝ) (p : Site B) :
    weight δ U w (-p) = weight δ U w p := by
  have hh : Low δ U (-p) ↔ Low δ U p := by rw [Low,Low,jac_neg hB,Duet.reflect]
  by_cases hp : Low δ U p
  · rw [weight,weight,ite_eq_left (hh.mpr hp),ite_eq_left hp,jac_neg hB,Duet.reflect]
  · rw [weight,weight,ite_eq_right (mt hh.mp hp),ite_eq_right hp]

omit [NeZero B] in
theorem capped (hd : 0 < δ) (U : ℝ) (hw : 0 < w) (p : Site B) :
    weight δ U w p ≤ ceiling δ := by
  rw [weight,ceiling]
  split
  · rename_i hp
    have hj := hd.trans_le hp.1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hp.1 (by positivity : 0 ≤ w^2 * (4*π)),
      sq_nonneg (Duet.band p)]
  · positivity

theorem ceiling_pos (hd : 0 < δ) : 0 < ceiling δ := by unfold ceiling;positivity

theorem capped_normalized (hd : 0 < δ) (hw : 0 < w) (ho : 0 < I)
    (hv : volume B * (w*I) ≤ ∑ p : Site B, weight δ U w p) (p : Site B) :
    scaled 1 (weight δ U w) p ≤ (ceiling δ/(w*I))/volume B := by
  rw [scaled,one_pow,one_mul,div_right_comm]
  have hp := volume_pos B
  have hc := ceiling_pos hd
  exact (div_le_div₀ hc.le (capped hd U hw p) (mul_pos hp (mul_pos hw ho)) hv).trans_eq (by ring)

namespace Range
variable (s : Range B r K δ C ε U h D)
include s

theorem calibrated (hK : r*π ≤ ∫ t in Atlas.cut K, profile t)
    (hL : r*L ≤ 2*log (D/(4*h))) (hl : 4*π ≤ r^4*L)
    (ha : 0 < a) (hw : 0 < w) (hc : 1 ≤ b)
    (ht : (1+a)*t^2/(r^4*L) ≤ b*w^2) (hp : weight δ U w p ≠ 0) :
    unitCost (Duet.tip B) a t (prob C U h D) p * weight δ U w p ≤ b*w^2 := by
  have hs := support hp
  have hj := s.axis.trans_le hs.1
  have h₁ := s.rate_le hK hs hL hl
  have h₂ : (1+a)*t^2 * Weave.rate (Duet.tip B) p (prob C U h D) ≤
      b*w^2 * (4*π*jac p) := by
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (1+a)*t^2)).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right ht (by positivity))
  rw [weight,ite_eq_left hs,unitCost,Weave.dispersion,←mul_div_assoc,
    div_le_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left
    (add_le_add (le_mul_of_one_le_left (sq_nonneg (Duet.band p)) hc) h₂)
    (sq_nonneg w)
  linarith only [he]

end Range
end Scatter
end Moat
