module

public import Moat.TrackWeight

/-! # A weighted covering estimate with the local energy on the second leg
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Track
open Moat.Chords Moat.Localized Moat.Spectral Moat.Dual
variable {L H : ℕ} [NeZero L] {I : Type} [Fintype I]
    {c p k q z : Site L} {Z S R : Finset (Site L)}
    {T : Family L Unit I} {ψ : Wave (Site L)}
    {a b d r t s u v w A D : ℝ}


variable {C : Site L → Finset (Site L)} {W : Site L → Site L → I → ℝ}
    {e : Site L → ℝ} {B : ℝ}


def tax (d : ℝ) (q : Site L) := 8*(1+height q^2/d^2)

omit [NeZero L] in
theorem tax_nonneg (d : ℝ) (q : Site L) : 0 ≤ tax d q := by
  unfold tax
  positivity

omit [NeZero L] in
theorem tax_weight (hd : 0 < d) (h : height k ≤ height q+d) :
    1 ≤ Track.weight d k * tax d q := by
  have hk := height_nonneg k
  rw [Track.weight,tax,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  field_simp
  linarith only [pow_le_pow_left₀ (by positivity) (show d+height k ≤ 2*d+height q by linarith) 2,
    sq_nonneg (2*d-height q),sq_nonneg (height q)]

theorem charge (ψ : Wave (Site L)) (R : Finset (Site L)) (d : ℝ) :
    Lens.amount ψ R (tax d) ≤ 8*(occ ψ R + kinetic ψ / d^2) := by
  have hs : ∑ q ∈ R, height q^2*‖mode q ψ‖^2 ≤ kinetic ψ := by
    rw [kinetic_eq]
    simp only [height,sq_abs]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right hs (sq_nonneg d))) (by norm_num : (0:ℝ) ≤ 8))
  rw [Lens.amount,occ,sum_div,←sum_add_distrib,mul_sum]
  exact sum_le_sum fun q _ => le_of_eq (by rw [tax];ring)

def total (Z : Finset (Site L)) (u d : ℝ) := 512000*u*d*volume L/Z.card

theorem cover (hh : Grid L H u) (hd : 0 < d) (hu : 0 < u)
    (hl : 1 ≤ d*L) (hL : 1 ≤ u*L) (hz : 0 < (Z.card:ℝ))
    (ha : ∀ z ∈ Z, ∀ q ∈ R, gap (q-z) q ≤ 64*u ∧ height (q-z) ≤ height q+d)
    (c : Site L) :
    Lens.cover Z (Lens.one (box H c R)) (tax d) (total Z u d) := by
  let w (k : Site L) := cut (ball c (128*u)) (Track.weight d) k
  have hv := volume_pos L
  have hp (a : Site L) : 0 ≤ w (-a) := by
    unfold w cut
    split
    · exact weight_pos ..
    exact le_rfl
  refine ⟨by unfold total;positivity,tax_nonneg d,fun a => w (-a),hp,?_,?_⟩
  · rw [total,div_mul_cancel₀ _ hz.ne',←Equiv.neg_apply,
      Equiv.sum_comp (Equiv.neg (Site L)) w]
    simp only [w,cut,←sum_filter,filter_mem_eq_inter,univ_inter]
    exact (weight_sum hd (by positivity : 0 < 128*u) hl (by linarith) c).trans_eq (by ring)
  intro a q hq he
  have hx : q ∈ box H c R := by_contra fun hn => hq (by simp [Lens.one,cut,hn])
  have hg := ha (a+q) he q (mem_filter.mp hx).1
  rw [show q-(a+q) = -a by abel] at hg
  have ht : -a ∈ ball c (128*u) := mem_filter.mpr ⟨mem_univ _,by
    linarith only [gap_tri (-a) q c,hg.1,hh.off (mem_filter.mp hx).2]⟩
  change 1 ≤ cut (ball c (128*u)) (Track.weight d) (-a) * _
  rw [cut,ite_eq_left ht]
  exact tax_weight hd hg.2

end Track
end Moat
