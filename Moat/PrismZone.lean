module

public import Moat.PrismRadial
public import Moat.GlideSequence

/-! # The distant leg is resolved on every intermediate shell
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

variable {K : Square L} {c e : ℝ}


def zone (L : ℕ) [NeZero L] (τ : ℝ) : Finset (Site L) :=
  univ.filter fun q => τ/2 ≤ |s q.2| ∧ |s q.2| ≤ 32*τ

theorem zone_of_gap (hτ : 0 < τ) (hl : τ ≤ |s l.2|) (hl' : |s l.2| ≤ 16*τ)
    (hg : gap l q ≤ τ/2) : q ∈ zone L τ := by
  have hv := abs_le.mp ((abs_abs_sub_abs_le ..).trans ((sine_gap l q).trans hg))
  exact mem_filter.mpr ⟨mem_univ _,by linarith only [hl,hv.2],by linarith only [hl',hv.1,hτ]⟩

theorem found (hτ : 0 < τ) (ht : 0 < t) (ht' : 10^28*t ≤ τ^2)
    (hk : Thin t k) (hq : Thin t q) (ha : Anchor τ t (k+q)) :
    k ∈ zone L τ ∨ q ∈ zone L τ := by
  obtain ⟨l,v,⟨hl,hv,_,_,hc⟩,hp,_⟩ := ha
  rw [dist_comm] at hp
  have hm := compatible hc hτ (by positivity) (by linarith : 10^24*(100*t) ≤ τ^2)
    hl hv (hk.trans (by linarith)) (hq.trans (by linarith)) (by linarith)
  have he : 10^22*(100*t)/τ ≤ τ/2 := by field_simp; linarith
  rcases hm with hm|hm
  · exact Or.inr (zone_of_gap hτ hc.2.1 hc.2.2 ((le_add_of_nonneg_left
      (gap_nonneg l k)).trans (hm.trans he)))
  exact Or.inl (zone_of_gap hτ hc.2.1 hc.2.2 ((le_add_of_nonneg_left
    (gap_nonneg l q)).trans (hm.trans he)))

theorem target_detected (p : Sector r τ Z f g) (ψ : Wave (Site L)) (M : Family L Unit (Site L))
    (hh : 0 < h) (hht : h ≤ t) (ht' : 10^28*t ≤ τ^2) :
    Detected (bundle ψ M (Glide.target Z f g r τ h)) (zone L τ) t := by
  have ht := hh.trans_le hht
  have hy := tiles_blur (L:=L) p.pos p.top hh (by linarith)
  intro k hk q hq he
  have h₀ := mem_shell.mp hk
  have h₁ := mem_shell.mp hq
  by_contra hn
  apply he
  refine sum_eq_zero fun _ _ => sum_eq_zero fun i _ => mul_eq_zero_of_left ?_ _
  rw [Glide.target,smear_value,sum_eq_zero,zero_div]
  intro z hz
  rw [Lens.raw,add_right_comm]
  by_contra ha
  have hv := hy.shift z hz (k+q)
  rw [dist_comm] at hv
  exact hn (found p.pos ht ht' h₀ h₁
    (p.anchor ha (hv.trans hht) (by linarith) h₀ h₁ (by rw [dist_zero];linarith)))

def bulk (ψ : Wave (Site L)) (h τ a : ℝ) :=
  10^122*(√(volume L/τ) + √(fund ψ h univ)/(τ*√a))

def localFee (ψ : Wave (Site L)) (h τ a : ℝ) :=
  10^108*h*(√(fund ψ h (zone L τ))*√(fund ψ h univ))/√a

theorem bulk_pos (hτ : 0 < τ) (ha : 0 < a) : 0 ≤ bulk ψ h τ a := by
  unfold Prism.bulk
  positivity

theorem localFee_pos (hh : 0 < h) (ha : 0 < a) : 0 ≤ localFee ψ h τ a := by
  unfold localFee
  positivity

theorem target_raw (p : Sector r τ Z f g) (hu : ‖ψ‖ = 1) (hm : Free M)
    (hh : 0 < h) (hl : 1 ≤ h*L) (hha : h ≤ a) (hat : a ≤ t) (hτ : 10^4*a ≤ τ^2)
    (ha : a ≤ r*τ) :
    Raw ψ (bundle ψ M (Glide.target Z f g r τ h)) h t
      (Prism.bulk ψ h τ a/2) (10^106/(√t*√a)) := by
  have hs := p.pos
  have hp := hh.trans_le hha
  have ht := hp.trans_le hat
  intro S R hS hR
  refine (Prism.high p hu hm hh hl hha hat hτ ha hS hR).trans
    (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
  rw [price,Prism.span,Prism.bulk]
  have he := div_le_div_of_nonneg_right (budget_mono ψ h (subset_univ R))
    (show 0 ≤ τ*√a by positivity)
  calc
    _ = 10^106 * (√(volume L/τ) + √(fund ψ h R)/(τ*√a) +
        √(fund ψ h R)/(√t*√a)) * t := by
      field_simp
      ring_nf
      rw [sq_sqrt ht.le]
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, mul_div_assoc (10^106:ℝ)]
      apply mul_le_mul_of_nonneg_right _ ht.le
      linarith only [he, sqrt_nonneg (volume L/τ),
        show 0 ≤ √(fund ψ h univ)/(τ*√a) by positivity]

theorem target_far (p : Sector r τ Z f g) (hu : ‖ψ‖ = 1) (hm : Free M)
    (hh : 0 < h) (hl : 1 ≤ h*L) (hha : h ≤ a) (hat : a ≤ t) (hτ : 10^4*a ≤ τ^2)
    (ha : a ≤ r*τ) (ht' : τ^2 ≤ 10^28*t) :
    Radial ψ (bundle ψ M (Glide.target Z f g r τ h)) h t (Prism.bulk ψ h τ a) 0 := by
  have hs := p.pos
  have hp := hh.trans_le hha
  have ht := hp.trans_le hat
  intro S R hS hR _
  rw [add_zero]
  refine (target_raw p hu hm hh hl hha hat hτ ha S R hS hR).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ht.le) (sqrt_nonneg _))
  have he : τ ≤ 10^14*√t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt ht.le]
    exact ht'.trans_eq (by ring)
  have hv : 10^106/(√t*√a) * √(fund ψ h R) ≤ 10^120*(√(fund ψ h univ)/(τ*√a)) := by
    refine (mul_le_mul_of_nonneg_left (budget_mono ψ h (subset_univ R)) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div,mul_div_assoc',mul_comm (10^106:ℝ) _,mul_comm (10^120:ℝ) _,
      mul_div_assoc,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    field_simp
    linarith only [he]
  rw [Prism.bulk]
  linarith only [hv,sqrt_nonneg (volume L/τ),show 0 ≤ √(fund ψ h univ)/(τ*√a) by positivity]

theorem high_radial (p : Sector r τ Z f g) (hu : ‖ψ‖ = 1) (hm : Free M)
    (hh : 0 < h) (hl : 1 ≤ h*L) (hha : h ≤ a) (hat : a ≤ t) (hτ : 10^4*a ≤ τ^2)
    (ha : a ≤ r*τ) :
    Radial ψ (bundle ψ M (Glide.target Z f g r τ h)) h t (Prism.bulk ψ h τ a)
      (localFee ψ h τ a / √t) := by
  have hp := hh.trans_le hha
  have ht := hp.trans_le hat
  rcases le_total (10^28*t) (τ^2) with he|he
  · have hc := (target_raw p hu hm hh hl hha hat hτ ha).radial hh ht
      (div_nonneg (bulk_pos p.pos hp) (by norm_num)) (by positivity)
      (target_detected p ψ M hh (hha.trans hat) he)
    refine hc.increase ht (by linarith) ?_
    rw [localFee]
    have h₀ : (8:ℝ)*10^106 ≤ 10^108 := by norm_num
    refine le_trans (b:=8*10^106*h*(√(fund ψ h (zone L τ))*√(fund ψ h univ))/√a/√t)
      (le_of_eq (by ring)) ?_
    gcongr
  exact (target_far p hu hm hh hl hha hat hτ ha he).increase ht le_rfl
    (div_nonneg (localFee_pos hh hp) (sqrt_nonneg _))

end Prism
end Moat
