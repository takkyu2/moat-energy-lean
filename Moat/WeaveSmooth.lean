module

public import Moat.WeaveCost

/-! # A rank-one signed correction erasing the full tip marginal
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Weave
open Moat.Duet
variable {B : ℕ} [NeZero B] {Q p q r : Site B} {a b c d t n : ℝ}
    {f : Site B → ℝ} {A C P : Kernel B}

variable {b : Site B → ℝ} {m : ℝ}

def spread (b : Site B → ℝ) (A : Kernel B) (p q : Site B) := b p * col A q

def repair (Q : Site B) (b : Site B → ℝ) (A : Kernel B) := corrected Q A (spread b A)

theorem repair_sym (Q : Site B) (b : Site B → ℝ) (A : Kernel B) :
    Full Q (repair Q b A) := symmetric _ _

theorem col_total (A : Kernel B) : ∑ p, col A p = ∑ p, row A p := by
  unfold col row
  rw [sum_comm]

theorem col_pos (ha : ∀ p q, 0 ≤ A p q) (q : Site B) : 0 ≤ col A q :=
  sum_nonneg (fun p _ => ha p q)

theorem spread_col (hb : ∑ p, b p = 1) (A : Kernel B) (q : Site B) :
    col (spread b A) q = col A q := by
  simp only [col,spread,←sum_mul,hb,one_mul]

theorem spread_row (b : Site B → ℝ) (A : Kernel B) (p : Site B) :
    row (spread b A) p = b p * ∑ q, row A q := by
  change ∑ q, b p * col A q = _
  rw [←mul_sum,col_total]

theorem repair_marginal (hb : ∑ p, b p = 1) (A : Kernel B) (Q q : Site B) :
    marginal (repair Q b A) q = 2*(row A q + tail Q A q -
      b q * (∑ p, row A p) - tail Q (spread b A) q) := by
  have he : marginal (repair Q b A) q =
      marginal (sweep Q A) q - marginal (sweep Q (spread b A)) q := by
    simp only [repair,corrected,sub,marginal,Pi.sub_apply,sum_sub_distrib]
  rw [he,marginal_sweep,marginal_sweep,spread_col hb,spread_row]
  ring

theorem tail_spread (Q : Site B) (ha : ∀ p q, 0 ≤ A p q) (hb : ∀ p, b p ≤ m)
    (q : Site B) : tail Q (spread b A) q ≤ m * ∑ p, row A p := by
  refine (sum_le_sum (s := univ) (fun p _ =>
    mul_le_mul_of_nonneg_right (hb p) (col_pos ha (last Q p q)))).trans_eq ?_
  rw [←mul_sum,last_sum' Q q (col A),col_total]

theorem tail_pos (Q : Site B) (ha : ∀ p q, 0 ≤ A p q) (q : Site B) :
    0 ≤ tail Q A q := sum_nonneg fun _ _ => ha _ _

theorem residual_bound (ha : ∀ p q, 0 ≤ A p q) (hb : ∀ p, 0 ≤ b p)
    (hb' : ∑ p, b p = 1) (hm : ∀ p, b p ≤ m)
    (hr : ∀ p, row A p = t*f p) (hs : ∑ p, f p = t^2)
    (he : ∀ p, tail Q A p ≤ m*t^3) :
    Duet.first (Duet.residual t f (repair Q b A)) ≤ 24 * (volume B*m) * t^6 := by
  have hu : ∑ p, row A p = t^3 := by simp_rw [hr,←mul_sum,hs];ring
  have ht : 0 ≤ t^3 := hu ▸ (show 0 ≤ ∑ p, row A p by
    exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => ha _ _)))
  have hv : ∑ p, tail Q (spread b A) p = t^3 := by
    rw [sum_tail,←col_total]
    simp_rw [spread_col hb',col_total,hu]
  have hw : ∑ p, tail Q A p = t^3 := (sum_tail Q A).trans hu
  have hi : ∑ p, b p*t^3 = t^3 := by rw [←sum_mul,hb',one_mul]
  have hh (p : Site B) :
      Duet.residual t f (repair Q b A) p ^ 2 ≤
      (8*(m*t^3))*(tail Q A p + b p*t^3 + tail Q (spread b A) p) := by
    let x := tail Q A p
    let y := b p * t^3
    let z := tail Q (spread b A) p
    have h₁ : 0 ≤ x := tail_pos Q ha p
    have h₂ : 0 ≤ y := mul_nonneg (hb p) ht
    have h₃ : 0 ≤ z := tail_pos Q (fun i j => mul_nonneg (hb i) (col_pos ha j)) p
    have h₄ : x ≤ m*t^3 := he p
    have h₅ : y ≤ m*t^3 := mul_le_mul_of_nonneg_right (hm p) ht
    have h₆ : z ≤ m*t^3 := (tail_spread Q ha hm p).trans_eq (by rw [hu])
    have hx : Duet.residual t f (repair Q b A) p = 2*(x-y-z) := by
      rw [Duet.residual,repair_marginal hb',hu,hr]
      unfold x y z;ring
    rw [hx]
    change _ ≤ (8*(m*t^3))*(x+y+z)
    nlinarith only [mul_nonneg h₁ h₂,mul_nonneg h₁ h₃,sq_nonneg (y-z),
      mul_le_mul_of_nonneg_right h₄ h₁,mul_le_mul_of_nonneg_right h₅ h₂,
      mul_le_mul_of_nonneg_right h₆ h₃,sq_nonneg x]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun p _ => hh p)
    (volume_pos B).le).trans_eq ?_
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,hv,hw,hi]
  ring

end Weave
end Moat
