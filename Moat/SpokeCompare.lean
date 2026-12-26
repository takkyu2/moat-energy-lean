module

public import Moat.SpokeBasic

/-! # Match the narrow-shell and coarse-shell arguments with the same cost
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Spoke
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Glide

variable {L : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b A B C : ℝ}
    {f g m : Site L → ℝ} {F J : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)}

open Moat.Jet

open Moat.Ribbon
variable {j n : ℕ} {K : Square L}


variable {u : ℝ} {W : Ribbon.Mask L}

theorem combine (hψ : ‖ψ‖ = 1) (hm : Free M) (p : Slice L h t r d τ)
    (hw : Window r d τ Z f m) (hs : S ⊆ shell L t) (hr : R ⊆ shell L t)
    (hu : 0 < u) (hu' : u ≤ 1) (hh : h ≤ u^2*t)
    (h₁ : |rect (bundle ψ M (adj Z f m - W)) S R| ≤
      10^18*(u^2*t/(r*τ))*Relay.rankFee L r t (occ ψ R)*√(occ ψ S))
    (h₂ : |rect (bundle ψ M (W - Glide.target Z f m r τ (u^2*t))) S R| ≤
      10^122*(u^2*t/(r*τ))*Prism.price ψ h R τ t (u^2*t)*√(occ ψ S)) :
    |rect (bundle ψ M (adj Z f m - Glide.target Z f m r τ h)) S R| ≤
      10^124*cost ψ R h t r τ u*√(occ ψ S) := by
  have ht := p.tpos
  have hτ := p.tau
  have hr' := p.rpos
  have ha := mul_le_of_le_one_left ht.le
    ((pow_le_of_le_one hu.le hu' (by decide : (2:ℕ) ≠ 0)).trans hu')
  have h₃ := Prism.moves hw.toSector hψ hm p.pos p.mesh hh ha
    (by linarith only [p.tiny,ht,ha]) hs hr
  rw [rect_bundle_sub] at h₁ h₂ h₃ ⊢
  refine (abs_sub_le _ (rect (bundle ψ M W) S R) _).trans
    ((add_le_add h₁ ((abs_sub_le ..).trans (add_le_add h₂ h₃))).trans ?_)
  rw [←add_mul,←add_mul,Prism.moving]
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  rw [mul_assoc (10^18:ℝ),mul_assoc (10^122:ℝ),mul_assoc (10^105:ℝ)]
  have hf := cost_pos (ψ:=ψ) (h:=h) (R:=R) ht hr' hτ hu.le
  linarith only [hf,rank_scaled p hu.le hu' ψ R,price_scaled p hu hu' ψ R]

theorem precise (hψ : ‖ψ‖ = 1) (hm : Free M) (p : Slice L h t r d τ)
    (hw : Window r d τ Z f m) (hs : S ⊆ shell L t) (hr : R ⊆ shell L t)
    (hu : 0 < u) (hu' : u ≤ 1) (hf : Scale L h t r d τ (u^2)) :
    |rect (bundle ψ M (adj Z f m - Glide.target Z f m r τ h)) S R| ≤
      10^124*cost ψ R h t r τ u*√(occ ψ S) := by
  have ht := p.tpos
  have hτ := p.tau
  have hh := p.rpos
  have hy := tiles_blur (L:=L) hτ p.top (by positivity : 0 < u^2*t)
    (by linarith only [ht,p.tiny,hf.at])
  refine combine hψ hm p hw hs hr hu hu' hf.fine (Ribbon.drift hψ hm p.layer hw
    p.ratio hy hf.at p.outer hs hr) ?_
  rw [Glide.target,←smear_sub,corrected]
  refine (Jet.central hw hf hy hs hr hm hψ).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) hf.weight_pos.le)
    (price_pos hτ ht hy.size)) (sqrt_nonneg _)

theorem coarse (hψ : ‖ψ‖ = 1) (hm : Free M) (p : Slice L h t r d τ)
    (hw : Window r d τ Z f m) (hs : S ⊆ shell L t) (hr : R ⊆ shell L t) :
    |rect (bundle ψ M (adj Z f m - Glide.target Z f m r τ h)) S R| ≤
      10^124*cost ψ R h t r τ 1*√(occ ψ S) := by
  have ht := p.tpos
  have hy := tiles_blur (L:=L) p.tau p.top ht (by linarith only [p.tiny,ht])
  refine combine hψ hm p hw hs hr zero_lt_one le_rfl (by simpa using p.inner)
    (W:=smear (tiles L τ t) (source Z f m)) ?_ ?_
  · simpa only [one_pow,one_mul] using plain_error hψ hm p hw hs hr hy
  simpa only [one_pow,one_mul] using plain_center hψ hm p hw hs hr

theorem estimate (hψ : ‖ψ‖ = 1) (hm : Free M) (p : Slice L h t r d τ)
    (hw : Window r d τ Z f m) (hs : S ⊆ shell L t) (hr : R ⊆ shell L t) :
    |rect (bundle ψ M (adj Z f m - Glide.target Z f m r τ h)) S R| ≤
      10^154*cost ψ R h t r τ (loss h t r d τ)*√(occ ψ S) := by
  have ht := p.tpos
  have hh := p.rpos
  have hτ := p.tau
  have hx := loss_pos (h:=h) (t:=t) (r:=r) (d:=d) hτ
  rcases le_total (loss h t r d τ) (1/10^30) with he|he
  · exact (precise hψ hm p hw hs hr hx (by linarith) (p.fine he)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by norm_num) (cost_pos ht hh hτ hx.le)) (sqrt_nonneg _))
  refine (coarse hψ hm p hw hs hr).trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
  rw [cost,cost]
  have hn : 0 ≤ t/(r*τ)*√(fund ψ h R) := by positivity
  linarith only [show 0 ≤ t*√(volume L/τ) by positivity,mul_le_mul_of_nonneg_right he hn]

end Spoke
end Moat
