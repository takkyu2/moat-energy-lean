module

public import Moat.ScatterSum

/-! # Normalization and exact cost of an assigned conditional law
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

def prob (C U h D : ℝ) (p k : Site B) :=
  raw C U h D p k / total C U h D p

def horiz (k : Site B) := node (k - Duet.tip B).1

def height (C : ℝ) (k : Site B) := (6+(2+C)^2)*horiz k ^ 2

omit [NeZero B] in
theorem raw_nonneg (C U h D : ℝ) (p k : Site B) : 0 ≤ raw C U h D p k := line_pos ..

theorem total_nonneg (C U h D : ℝ) (p : Site B) : 0 ≤ total C U h D p :=
  sum_nonneg fun _ _ => raw_nonneg ..

theorem prob_nonneg (C U h D : ℝ) (p k : Site B) : 0 ≤ prob C U h D p k :=
  div_nonneg (raw_nonneg ..) (total_nonneg ..)

theorem prob_sum (hp : 0 < total C U h D p) : ∑ k, prob C U h D p k = 1 := by
  simp only [prob,←sum_div]
  exact div_self hp.ne'

theorem allowed_of_ne (he : prob C U h D p k ≠ 0) :
    allowed C U h D p (k-Duet.tip B).1 (k-Duet.tip B).2 := by
  by_contra hn
  exact he (by rw [prob,raw,line,ite_eq_right hn,zero_div])

omit [NeZero B] in
theorem at_head (k : Site B) :
    head B (k-Duet.tip B).1 (k-Duet.tip B).2 = k := by
  change Duet.tip B + (k-Duet.tip B) = k
  exact add_sub_cancel ..

theorem prob_cost (C U h D : ℝ) (p k : Site B) :
    toll (Duet.tip B) Weave.dispersion p k * prob C U h D p k ^ 2 =
      prob C U h D p k / total C U h D p := by
  by_cases hn : prob C U h D p k = 0
  · simp [hn]
  have he : prob C U h D p k = 1 / toll (Duet.tip B) Weave.dispersion p k / total C U h D p := by
    rw [prob,raw,line,ite_eq_left (allowed_of_ne hn),price,at_head]
  have hx : toll (Duet.tip B) Weave.dispersion p k ≠ 0 :=
    fun hz => hn (by rw [he,hz];simp)
  rw [he]
  field_simp

theorem rate_eq (hp : 0 < total C U h D p) :
    Weave.rate (Duet.tip B) p (prob C U h D) = volume B / total C U h D p := by
  simp only [Weave.rate,moment,prob_cost,←sum_div,prob_sum hp,mul_one_div]

namespace Range
variable (s : Range B r K δ C ε U h D)
include s

theorem room (hK : r*π ≤ ∫ t in Atlas.cut K, profile t) (hp : Low δ U p)
    {L : ℝ} (hL : r*L ≤ 2*log (D/(4*h))) (hl : 4*π ≤ r^4*L) :
    volume B ≤ total C U h D p := by
  have hj := s.axis.trans_le hp.1
  apply le_of_mul_le_mul_left _ (show 0 < 4*π*jac p by positivity)
  exact (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (by positivity) (jac_le p)).trans hl) (volume_pos B).le).trans
    (s.total_lower hK hp hL)

theorem rate_le (hK : r*π ≤ ∫ t in Atlas.cut K, profile t) (hp : Low δ U p)
    {L : ℝ} (hL : r*L ≤ 2*log (D/(4*h))) (hl : 4*π ≤ r^4*L) :
    Weave.rate (Duet.tip B) p (prob C U h D) ≤ 4*π*jac p / (r^4*L) := by
  have he := (volume_pos B).trans_le (s.room hK hp hL hl)
  rw [rate_eq he,div_le_div_iff₀ he ((by positivity : 0 < 4*π).trans_le hl),mul_comm (volume B)]
  exact s.total_lower hK hp hL

end Range
end Scatter
end Moat
