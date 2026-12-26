module

public import Moat.PrismFund

/-! # Area and normal terms with independent translation and shell widths
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Prism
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
open Moat.Glide
variable {h : ℝ} {n m : ℕ} {D : Finset (Site L)}


def depth (τ t a : ℝ) := 10^15*a*(1+t/τ^2)
def span (τ t : ℝ) := √t+t/τ

def price (ψ : Wave (Site L)) (h : ℝ) (R : Finset (Site L)) (τ t a : ℝ) :=
  t*√(volume L/τ) + Prism.span τ t/√a*√(fund ψ h R)

theorem span_pos (hτ : 0 < τ) (ht : 0 < t) : 0 < Prism.span τ t := by
  unfold Prism.span;positivity

theorem price_pos (hτ : 0 < τ) (ht : 0 < t) (ha : 0 < a) :
    0 ≤ price ψ h R τ t a := by
  have := span_pos hτ ht
  unfold price
  positivity

theorem depth_lower (hτ : 0 < τ) (ht : 0 < t) (ha : 0 < a) : a ≤ depth τ t a := by
  unfold depth
  linarith only [ha,show 0 ≤ a*(t/τ^2) by positivity]

omit [NeZero L] in
theorem shifted (hτ : 0 < τ) (ht : 0 < t) (ha : 0 < a) (ha' : a ≤ τ^2)
    (hq : |s q.2| ≤ 10^14*τ + 100*t/τ) (hp : SpanPair.dist τ k q ≤ a) :
    height k ≤ height q+depth τ t a := by
  have hh := slide hτ (b:=10^14+100*t/τ^2) (k:=q) (q:=k)
    (hq.trans_eq (by field_simp)) ha' hp
  rw [depth]
  rw [mul_div_assoc] at hh
  linarith only [hh,ha,show 0 ≤ a*(t/τ^2) by positivity]

omit [NeZero L] in
theorem covered (hy : Blur τ a Y) (hat : a ≤ t)
    (hz : z ∈ Y) (hq : q ∈ Glide.reach τ t R) :
    gap (q-z) q ≤ 64*(t/τ) ∧ height (q-z) ≤ height q+depth τ t a :=
  ⟨(hy.covered hat hz hq).1,shifted hy.theta (hy.size.trans_le hat)
    hy.size hy.small (mem_filter.mp hq).2 (hy.minus hz q)⟩

theorem rate (hy : Blur τ a Y) (ht : 0 < t) :
    Track.total Y (t/τ) (depth τ t a) ≤ 10^24*(Prism.span τ t/√a)^2 := by
  have hτ := hy.theta
  have ha := hy.size
  have hv := volume_pos L
  rw [Track.total,div_le_iff₀ hy.pos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hy.area (by positivity))
  rw [depth,div_pow,sq_sqrt ha.le]
  have he : t+t^2/τ^2 ≤ (Prism.span τ t)^2 := by
    rw [Prism.span,add_sq,sq_sqrt ht.le,div_pow]
    linarith only [show 0 ≤ √t*(t/τ) by positivity]
  field_simp
  field_simp at he
  linarith only [he,show 0 ≤ τ^2*(Prism.span τ t)^2 by positivity]

theorem count (hy : Blur τ a Y) (ht : 0 < t) (hh : 0 < h) (hha : h ≤ a)
    (A : ℝ) (ψ : Wave (Site L)) (S R : Finset (Site L)) :
    occ ψ S * (16*(10^9*(10^46)^2)*A^2*
      (2*(51200*(t/τ)*t*volume L)+ Track.total Y (t/τ) (depth τ t a)*
        Lens.amount ψ (Glide.reach τ t R) (tax (depth τ t a)))) ≤
      (10^70*A*price ψ h R τ t a*√(occ ψ S))^2 := by
  have hτ := hy.theta
  have ha := hy.size
  have hv := volume_pos L
  have h₁ := occ_nonneg ψ S
  have h₂ := fund_pos ψ h R
  have h₃ : 0 ≤ Lens.amount ψ (Glide.reach τ t R) (tax (depth τ t a)) := fund_pos ..
  have he := (fund_height ψ hh (hha.trans (depth_lower hτ ht ha))
    (Glide.reach τ t R)).trans (fund_mono ψ h (filter_subset ..))
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul (rate hy ht) he h₃ (by positivity))) (by positivity)) h₁) ?_
  rw [price,mul_pow,sq_sqrt h₁,mul_pow,mul_pow,add_sq,mul_pow t,
    sq_sqrt (by positivity : 0 ≤ volume L/τ),mul_pow (Prism.span τ t/√a),sq_sqrt h₂,
    show 51200*(t/τ)*t*volume L = 51200*(t^2*(volume L/τ)) by ring]
  have := span_pos hτ ht
  linarith only [show 0 ≤ A^2*occ ψ S*(t^2*(volume L/τ)) by positivity,
    show 0 ≤ A^2*occ ψ S*((Prism.span τ t/√a)^2*fund ψ h R) by positivity,
    show 0 ≤ A^2*occ ψ S*(t*√(volume L/τ)*(Prism.span τ t/√a*√(fund ψ h R))) by positivity]

theorem estimate (hy : Blur τ a Y) (hat : a ≤ t) (hh : 0 < h) (hha : h ≤ a)
    (hL' : 1 ≤ h*L)
    (hr : R ⊆ shell L t) (hm : Free M) (hu : ‖ψ‖ = 1)
    (hc : Anchored τ t Y S R W) (hA : 0 ≤ A)
    (hw : ∀ {H : ℕ}, Track.Grid L H (t/τ) → ∀ p q, Visible Y S R W p q →
      ∀ c, Offset H c q → Control H W p c (A^2)) :
    |rect (bundle ψ M (smear Y (Track.mask W))) S R| ≤
      10^70*A*price ψ h R τ t a*√(occ ψ S) := by
  have ht := hy.size.trans_le hat
  have hl := hL'.trans (mul_le_mul_of_nonneg_right (hha.trans hat) (Nat.cast_nonneg _))
  have htu : t ≤ t/τ := (le_div_iff₀ hy.theta).mpr (mul_le_of_le_one_right ht.le hy.top)
  have hL := hl.trans (mul_le_mul_of_nonneg_right htu (Nat.cast_nonneg _))
  have he' := hha.trans (depth_lower hy.theta ht hy.size)
  have hd := hL'.trans (mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg _))
  obtain ⟨H,hg⟩ := grid (ht.trans_le htu) hL
  have hx (p q : Site L) (he : Visible Y S (reach τ t R) W p q) : Visible Y S R W p q :=
    ⟨(mem_filter.mp he.1).1,he.2⟩
  have ha (p : Site L) : Cluster (Visible Y S (reach τ t R) W p) (10^46) (t/τ) :=
    SpanPair.cluster hy.theta ht (fun q he => hc p q (hx p q he))
  have he := apply_grid hg ht hl htu ((filter_subset ..).trans hr) hy.pos hm hu
    (by norm_num : (1:ℝ) ≤ 10^46) ha (sq_nonneg A) (fun p q hv => hw hg p q (hx p q hv))
    (Track.cover hg (hh.trans_le he') (ht.trans_le htu) hd hL hy.pos
      (fun _ hz _ hq => covered hy hat hz hq))
  rw [Glide.restrict hy.theta ht hc]
  apply le_of_sq_le_sq
  · rw [sq_abs]
    exact he.trans (count hy ht hh hha A ψ S R)
  exact mul_nonneg (mul_nonneg (by positivity) (price_pos hy.theta ht hy.size)) (sqrt_nonneg _)

end Prism
end Moat
