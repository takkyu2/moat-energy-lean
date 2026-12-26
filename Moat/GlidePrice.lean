module

public import Moat.GlideRange

/-! # The rectangular estimate for an anisotropic shift of any admissible thickness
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


def fare (ψ : Wave (Site L)) (S R : Finset (Site L)) (τ t a : ℝ) :=
  √(occ ψ S) * (t*√(volume L/τ) + t/a*√(occ ψ R))

theorem Blur.rate (h : Blur τ a Y) (ht : 0 < t) :
    total Y (t/τ) (10^15*t) ≤ 10^24*(t/a)^2 := by
  have hτ := h.theta
  have ha := h.size
  rw [total,div_le_iff₀ h.pos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.area (by positivity))
  have hv := volume_pos L
  field_simp
  linarith

theorem count_fee (h : Blur τ a Y) (ht : 0 < t)
    (A : ℝ) (ψ : Wave (Site L)) (S : Finset (Site L)) (hr : R ⊆ shell L t) :
    occ ψ S * (16*(10^9*(10^46)^2)*A^2*
      (2*(51200*(t/τ)*t*volume L)+total Y (t/τ) (10^15*t)*Lens.amount ψ (reach τ t R) (tax (10^15*t)))) ≤
      (10^70*A*fare ψ S R τ t a)^2
    := by
  have hτ := h.theta
  have ha := h.size
  have h₁ := occ_nonneg ψ S
  have h₂ := occ_nonneg ψ R
  have hv := volume_pos L
  have h₃ : 0 ≤ Lens.amount ψ (reach τ t R) (tax (10^15*t)) :=
    sum_nonneg fun q _ => mul_nonneg (tax_nonneg ..) (sq_nonneg _)
  have hc := (no_tax (by positivity : 0 < 10^15*t) (by linarith)
    ((filter_subset ..).trans hr : reach τ t R ⊆ shell L t) ψ).trans
    (mul_le_mul_of_nonneg_left (occ_mono ψ (filter_subset ..)) (by norm_num))
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul (h.rate ht) hc h₃ (by positivity))) (by positivity)) h₁) ?_
  rw [fare,mul_pow _ (√(occ ψ S)*_),mul_pow (√(occ ψ S)),sq_sqrt h₁,
    add_sq,mul_pow t,sq_sqrt (by positivity : 0 ≤ volume L/τ),mul_pow (t/a),sq_sqrt h₂]
  rw [show 51200*(t/τ)*t*volume L = 51200*(t^2*(volume L/τ)) by ring,mul_pow (10^70:ℝ)]
  linarith only [show 0 ≤ A^2*occ ψ S*(t^2*(volume L/τ)) by positivity,
    show 0 ≤ A^2*occ ψ S*((t/a)^2*occ ψ R) by positivity,
    show 0 ≤ A^2*occ ψ S*(t*√(volume L/τ)*(t/a*√(occ ψ R))) by positivity]

theorem estimate (h : Blur τ a Y) (hat : a ≤ t) (hl : 1 ≤ t*L)
    (hr : R ⊆ shell L t) (hm : Free M) (hu : ‖ψ‖ = 1)
    (hc : Anchored τ t Y S R W) (hA : 0 ≤ A)
    (hw : ∀ {H : ℕ}, Track.Grid L H (t/τ) → ∀ p q, Visible Y S R W p q →
      ∀ c, Offset H c q → Control H W p c (A^2)) :
    |rect (bundle ψ M (smear Y (Track.mask W))) S R| ≤
      10^70*A*fare ψ S R τ t a := by
  have ht := h.size.trans_le hat
  have htu : t ≤ t/τ := (le_div_iff₀ h.theta).mpr (mul_le_of_le_one_right ht.le h.top)
  have hL := hl.trans (mul_le_mul_of_nonneg_right htu (Nat.cast_nonneg _))
  have hd : 1 ≤ 10^15*t*L := by linarith only [hl]
  obtain ⟨H,hh⟩ := grid (ht.trans_le htu) hL
  have hx (p q : Site L) (he : Visible Y S (reach τ t R) W p q) : Visible Y S R W p q :=
    ⟨(mem_filter.mp he.1).1,he.2⟩
  have ha (p : Site L) : Cluster (Visible Y S (reach τ t R) W p) (10^46) (t/τ) :=
    SpanPair.cluster h.theta ht (fun q he => hc p q (hx p q he))
  have he := apply_grid hh ht hl htu ((filter_subset ..).trans hr) h.pos hm hu
    (by norm_num : (1:ℝ) ≤ 10^46) ha (sq_nonneg A) (fun p q hv => hw hh p q (hx p q hv))
    (Track.cover hh (by positivity : 0 < 10^15*t) (ht.trans_le htu) hd hL h.pos
      (fun _ hz _ hq => h.covered hat hz hq))
  rw [restrict h.theta ht hc]
  apply le_of_sq_le_sq
  · rw [sq_abs]
    exact he.trans (count_fee h ht A ψ S hr)
  have := h.size
  unfold fare
  positivity

end Glide
end Moat
