module

public import Moat.ScatterCap

/-! # Disjoint labels of the main trimer and the cost of smearing the low leg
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

namespace Range
variable (s : Range B r K δ C ε U h D)
include s

theorem distinct (hp : Low δ U p) (he : prob C U h D p k ≠ 0) :
    Low δ U p ∧ ¬jac p ≤ δ/2 ∧ jac k ≤ δ/2 ∧ ¬Low δ U (last (Duet.tip B) p k) ∧
      ¬jac (last (Duet.tip B) p k) ≤ δ/2 := by
  obtain ⟨_,hi,hj,hx⟩ := allowed_of_ne he
  have ht := s.strip hi
  have hv := head_jac s.box (k-Duet.tip B).1 (k-Duet.tip B).2
  have hm := other_jac s.even p (k-Duet.tip B).1 (k-Duet.tip B).2
  unfold other at hm hx
  rw [at_head] at hv hm hx
  refine ⟨hp,?_,?_,fun hh => hx.not_ge hh.2,?_⟩ <;> linarith [hp.1,s.axis]

theorem separated {f : Site B → ℝ} {t : ℝ} (hf : ∀ p, f p ≠ 0 → Low δ U p) :
    Separated (Duet.tip B) (assign t f (prob C U h D)) := by
  refine separate (near := fun p => jac p ≤ δ/2) (low := Low δ U) fun p k hk => ?_
  rw [assign] at hk
  exact s.distinct (hf p (right_ne_zero_of_mul (left_ne_zero_of_mul hk))) (right_ne_zero_of_mul hk)

theorem band_other (p : Site B) (i j : ZMod B) :
    |Duet.band (other p i j)| ≤ |Duet.band p| + |node i| + |node j| := by
  have he (x a : ℝ) : |cos (x+a)-cos x| ≤ |a| := by
    simpa only [add_sub_cancel_left] using abs_cos_sub_cos_le (x+a) x
  rw [other_band s.even,node_band s.even]
  refine (abs_add_le ..).trans (add_le_add ?_ (he ..))
  rw [base,show cos (node p.1+node i) + cos (node p.2) - 1 =
    (cos (node p.1) + cos (node p.2)-1) + (cos (node p.1+node i) - cos (node p.1)) by ring]
  exact (abs_add_le ..).trans (add_le_add le_rfl (he ..))

theorem toll_bound {q : Site B} (he : prob C U h D p k ≠ 0) (hq : |Duet.band q| ≤ h) :
    toll (Duet.tip B) Weave.dispersion q k ≤ height C k := by
  obtain ⟨hx,hi,hj,_⟩ := allowed_of_ne he
  have hk := (s.head_size hi hj).2
  have hv := s.band_other q (k-Duet.tip B).1 (k-Duet.tip B).2
  unfold other at hv
  rw [at_head] at hk hv
  have h₁ : |Duet.band q| ≤ |horiz k| := hq.trans hx
  have h₂ : |Duet.band k| ≤ 2*|horiz k| := hk.trans
    (mul_le_mul_of_nonneg_right (by linarith [s.tol']) (abs_nonneg _))
  have h₃ : |Duet.band (last (Duet.tip B) q k)| ≤ (2+C)*|horiz k| := by
    unfold horiz;linarith only [hv,hj,hq,hx]
  have sq_le {a b : ℝ} (h : |a| ≤ b) : a^2 ≤ b^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  unfold toll Weave.dispersion height
  refine (add_le_add (add_le_add (sq_le h₁) (sq_le h₂)) (sq_le h₃)).trans ?_
  rw [mul_pow,mul_pow,sq_abs]
  nlinarith only [sq_nonneg (horiz k)]

theorem column_bound {f b : Site B → ℝ} {t : ℝ} (hb : ∀ q, b q ≠ 0 → |Duet.band q| ≤ h)
    (q k : Site B) (hq : b q ≠ 0) (hk : col (assign t f (prob C U h D)) k ≠ 0) :
    toll (Duet.tip B) Weave.dispersion q k ≤ height C k := by
  obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero hk
  rw [assign] at hp
  exact s.toll_bound (right_ne_zero_of_mul hp) (hb q hq)

theorem residual_row {f : Site B → ℝ} {t m : ℝ} (ht : 0 ≤ t) (hf : ∀ p, 0 ≤ f p)
    (hu : ∀ i, (∑ j, f (i,j)) ≤ a*t^2) (ha : 0 ≤ a)
    (hz : ∀ p, f p ≠ 0 → volume B ≤ total C U h D p)
    (hm : a*(10/(B*h)) ≤ m) (q : Site B) :
    tail (Duet.tip B) (assign t f (prob C U h D)) q ≤ m*t^3 := by
  refine tail_bound ht hf (envelope_pos h) hu (fun p k hp => s.ceiling (hz p hp) k) ?_ _ q
  have he : step B ≤ h := s.mesh.trans (mul_le_of_le_one_left s.hpos.le (by linarith [s.rho]))
  exact (mul_le_mul_of_nonneg_left (envelope_sum he) ha).trans hm

end Range
end Scatter
end Moat
