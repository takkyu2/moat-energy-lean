module

public import Moat.SpokeCost

/-! # The radial adjustment and the uncorrected error at coarse resolution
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


theorem right_base (hu : ‖ψ‖ = 1) (hm : Free M) (hl : Layer L r t)
    (hw : Window r d τ Z f m) (hs : S ⊆ shell L t) (hr : R ⊆ shell L t) :
    |rect (bundle ψ M (Ribbon.right Z f m r τ)) S R| ≤
      10^11*t*Relay.rankFee L r t (occ ψ R)*√(occ ψ S) := by
  have ht := hl.pos
  have hg := (quotients hw).1
  rw [Ribbon.right,Ribbon.join,Relay.both_rect]
  have h₁ := Ribbon.first hu hm hl hw.window (paid_bound hw.window hg hr)
    (paid_short hw.window hl.mesh' _ R) hr (by positivity) zero_le_one
    (fun k (_ : k ∈ S) => hw.inner.bound k)
  have h₂ := Ribbon.second hu hm hl hw.window (paid_bound hw.window hg hs)
    (paid_short hw.window hl.mesh' _ S) hr zero_le_one (by positivity) (fun q _ => hw.inner.bound q)
  refine (abs_add_le ..).trans ((add_le_add h₁ h₂).trans ?_)
  rw [←add_mul,←add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [ht]) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))) (sqrt_nonneg _)

theorem left_base (hu : ‖ψ‖ = 1) (hm : Free M) (hl : Layer L r t)
    (hw : Window r d τ Z f m) (hd : d ≤ τ) (hs : S ⊆ shell L t) (hr : R ⊆ shell L t) :
    |rect (bundle ψ M (Ribbon.left Z f m r τ)) S R| ≤
      10^11*t*Relay.rankFee L r t (occ ψ R)*√(occ ψ S) := by
  have ht := hl.pos
  have hg := (quotients hw).2
  have hf := (arms hw hd).2
  rw [Ribbon.left,Ribbon.join,Relay.both_rect]
  have h₁ := Ribbon.first hu hm hl hw.window (plain hw.window hg R)
    (tip_short hw.window hl.mesh' _ R) hr (by positivity) ht.le
    (fun k (hk : k ∈ S) => (hf.tick_le k).trans (mem_shell.mp (hs hk)))
  have h₂ := Ribbon.second hu hm hl hw.window (plain hw.window hg S)
    (tip_short hw.window hl.mesh' _ S) hr ht.le (by positivity)
    (fun q hq => (hf.tick_le q).trans (mem_shell.mp (hr hq)))
  refine (abs_add_le ..).trans ((add_le_add h₁ h₂).trans ?_)
  rw [←add_mul,←add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [ht]) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))) (sqrt_nonneg _)

theorem plain_error (hu : ‖ψ‖ = 1) (hm : Free M) (p : Slice L h t r d τ)
    (hw : Window r d τ Z f m) (hs : S ⊆ shell L t) (hr : R ⊆ shell L t)
    (hy : Blur τ t Y) :
    |rect (bundle ψ M (adj Z f m - smear Y (source Z f m))) S R| ≤
      10^18*(t/(r*τ))*Relay.rankFee L r t (occ ψ R)*√(occ ψ S) := by
  have ht := p.tpos
  have hτ := p.tau
  have hh := p.rpos
  have he : |rect (bundle ψ M (source Z f m - smear Y (source Z f m))) S R| ≤
      10^11*(t/(r*τ))*Relay.rankFee L r t (occ ψ R)*√(occ ψ S) := by
    rw [Relay.average hy.pos]
    exact Relay.avg_bound hy.pos
      (fun _ hz => shift_main hu hm p.layer hw.toSector hy hz p.outer hr S)
  rw [rect_bundle_sub] at he ⊢
  rw [split_rect hh hτ,add_sub_right_comm]
  apply le_trans (abs_add_le ..)
  rw [abs_div,abs_of_pos (mul_pos hh hτ)]
  refine (add_le_add he (div_le_div_of_nonneg_right
    ((abs_add_le ..).trans (add_le_add (right_base hu hm p.layer hw hs hr)
      (left_base hu hm p.layer hw p.ratio hs hr))) (by positivity))).trans ?_
  field_simp
  linarith only [show 0 ≤ Relay.rankFee L r t (occ ψ R)*√(occ ψ S) by
    unfold Relay.rankFee;positivity]

theorem plain_center (hu : ‖ψ‖ = 1) (hm : Free M) (p : Slice L h t r d τ)
    (hw : Window r d τ Z f m) (hs : S ⊆ shell L t) (hr : R ⊆ shell L t) :
    |rect (bundle ψ M (smear (tiles L τ t) (source Z f m) -
      Glide.target Z f m r τ t)) S R| ≤
      10^122*(t/(r*τ))*Prism.price ψ h R τ t t*√(occ ψ S) := by
  have ht := p.tpos
  have hτ := p.tau
  have hh := p.rpos
  have hy := tiles_blur (L:=L) hτ p.top ht (by linarith only [p.tiny,ht])
  have ht' : 10^4*t ≤ τ^2 := by linarith only [p.tiny,ht]
  rw [Glide.target,←smear_sub,core_value,
    show (10:ℝ)^122*(t/(r*τ))=10^70*(10^52*(t/(r*τ))) by ring]
  exact Prism.estimate hy le_rfl p.pos p.inner p.mesh hr hm hu
    (fun _ _ he => (core_visible hw.toSector hy le_rfl ht' hs hr he).1)
    (by positivity) (fun hh _ _ he _ hc =>
      core_control hw.toSector hy le_rfl ht' p.outer hs hr hh he hc)

end Spoke
end Moat
