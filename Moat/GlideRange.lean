module

public import Moat.GlideBox

/-! # The normal term on a visible set is independent of its number of lattice points
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Glide
open Moat.SpanPair
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


open Moat.Track
variable {H : ℕ} {u : ℝ} {P i : Site L} {x y : Ix H}

open Moat.Opposite
variable {k' l' : Site L} {τ w a b : ℝ}


open Moat.Pane
variable {Q : Site L}

open Moat.Dual Moat.Localized
variable {S R X : Finset (Site L)} {N j : ℕ} {ψ : Wave (Site L)}
  {M : Family L Unit (Site L)} {rep : Repulsion}
  {W : Site L → Site L → Site L → ℝ} {U : Site L → Site L → ℝ}


def reach (τ t : ℝ) (R : Finset (Site L)) :=
  R.filter fun q => |s q.2| ≤ 10^14*τ+100*t/τ

def Anchored (τ t : ℝ) (Y S R : Finset (Site L)) (W : Site L → Site L → Site L → ℝ) :=
  ∀ P q, Visible Y S R W P q → Anchor τ t P ∧ Nearby τ t P q

theorem restrict (hτ : 0 < τ) (ht : 0 < t) (ha : Anchored τ t Y S R W)
    (ψ : Wave (Site L)) (M : Family L Unit (Site L)) :
    rect (bundle ψ M (smear Y (Track.mask W))) S R =
      rect (bundle ψ M (smear Y (Track.mask W))) S (reach τ t R) := by
  refine sum_congr rfl fun k hk => (sum_subset (filter_subset ..) ?_).symm
  intro q hq he
  have hh (i : Site L) : smear Y (Track.mask W) () i k q = 0 := by
    rw [smear,smooth,sum_eq_zero,zero_div]
    intro z hz
    rw [one_mul,Track.mask,add_right_comm]
    exact by_contra fun hn => by
      have hv := ha _ q ⟨hq,k,hk,z,hz,rfl,i,hn⟩
      exact he (mem_filter.mpr ⟨hq,hv.1.sine hτ ht hv.2⟩)
  simp only [bundle,hh,zero_mul,sum_const_zero]

omit [NeZero L] in
theorem high_slide (hτ : 0 < τ) (ha : 0 < a) (ha' : a ≤ τ^2) (hat : a ≤ t)
    (hq : |s q.2| ≤ 10^14*τ + 100*t/τ) (hp : SpanPair.dist τ k q ≤ a) :
    height k ≤ height q+10^15*t := by
  have hh := slide hτ (b:=10^14+100*t/τ^2) (k:=q) (q:=k)
    (hq.trans_eq (by field_simp)) ha' hp
  have ht := ha.trans_le hat
  have he := mul_le_mul_of_nonneg_left ha' (show 0 ≤ 100*t/τ^2 by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at he
  linarith only [hh,he,hat,ht]

omit [NeZero L] in
theorem Blur.covered (h : Blur τ a Y) (hat : a ≤ t)
    (hz : z ∈ Y) (hq : q ∈ reach τ t R) :
    gap (q-z) q ≤ 64*(t/τ) ∧ height (q-z) ≤ height q+10^15*t := by
  have ht := h.size.trans_le hat
  have hx := h.minus hz q
  refine ⟨(gap_le h.theta h.top hx).trans ?_,
    high_slide h.theta h.size h.small hat (mem_filter.mp hq).2 hx⟩
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) h.theta.le

theorem no_tax (hd : 0 < d) (ht : t ≤ d) (hr : R ⊆ shell L t) (ψ : Wave (Site L)) :
    Lens.amount ψ R (tax d) ≤ 16*occ ψ R := by
  rw [Lens.amount,occ,mul_sum]
  refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have he : height q ≤ d := (mem_shell.mp (hr hq)).trans ht
  rw [tax]
  linarith only [show height q^2/d^2 ≤ 1 from (div_le_one (by positivity)).mpr
    (pow_le_pow_left₀ (height_nonneg _) he 2)]

end Glide
end Moat
