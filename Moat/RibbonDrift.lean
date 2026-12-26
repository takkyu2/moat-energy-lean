module

public import Moat.RibbonSplit

/-! # Removing the average of the first-order corrected pair on any inner subrectangle
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ribbon
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Glide

variable {L : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b A B C : ℝ}
    {f g m : Site L → ℝ} {F J : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)}

open Moat.Jet


theorem shift_right (hu : ‖ψ‖ = 1) (hm : Free M) (hl : Layer L r t)
    (hz : Frame r Z) (hf : Arm r τ f) (hg : Arm r τ g) (hy : Blur τ a Y) (he : z ∈ Y)
    (ha : a ≤ t) (ht : t ≤ r*τ) (hs : S ⊆ shell L t) (hr : R ⊆ shell L t) :
    |rect (bundle ψ M (translate z (join f (paid (tip r Z g))))) S R| ≤
      10^17*a*Relay.rankFee L r t (occ ψ R)*√(occ ψ S) := by
  have hτ := hy.theta
  have hh := hz.1
  have ha' := hy.size
  have ht' := hl.pos
  rw [translate_join,Relay.both_rect]
  have h₁ := first hu hm hl hz (paid_bound hz hg hr) (paid_short hz hl.mesh' g R) hr
    (by positivity) (by positivity : 0 ≤ 50*(a/(r*τ))) (fun k (_ : k ∈ S) => hf.step hy he hh k)
  have h₂ := second hu hm hl hz (paid_step_bound hz hg hy he ht hs)
    (short_paid hz hl.mesh' hy he (ha.trans ht) g S) hr zero_le_one (by positivity)
    (fun q _ => hf.size q)
  refine (abs_add_le ..).trans ((add_le_add h₁ h₂).trans ?_)
  rw [←add_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  have hx : a/(r*τ)*t ≤ a :=
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ a/(r*τ))).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  linarith only [hx,ha']

theorem shift_left (hu : ‖ψ‖ = 1) (hm : Free M) (hl : Layer L r t)
    (hz : Frame r Z) (hf : Arm r τ f) (hg : Arm r τ g) (hy : Blur τ a Y) (he : z ∈ Y)
    (ha : a ≤ t) (ht : t ≤ r*τ) (hs : S ⊆ shell L t) (hr : R ⊆ shell L t) :
    |rect (bundle ψ M (translate z (join (tick f) (tip r Z g)))) S R| ≤
      10^17*a*Relay.rankFee L r t (occ ψ R)*√(occ ψ S) := by
  have hτ := hy.theta
  have hh := hz.1
  have ha' := hy.size
  have ht' := hl.pos
  rw [translate_join,Relay.both_rect]
  have h₁ := first hu hm hl hz (plain hz hg R) (tip_short hz hl.mesh' g R) hr
    (by positivity) (by positivity : 0 ≤ 70*a)
    (fun k (hk : k ∈ S) => hf.tick_step hy he hh ((mem_shell.mp (hs hk)).trans ht))
  have h₂ := second hu hm hl hz (step_bound hz hg hy he S)
    (short_step hz hl.mesh' hy he (ha.trans ht) g S) hr ht'.le (by positivity)
    (fun q hq => (hf.tick_le q).trans (mem_shell.mp (hr hq)))
  refine (abs_add_le ..).trans ((add_le_add h₁ h₂).trans ?_)
  rw [←add_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  have hx : a/(r*τ)*t ≤ a :=
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ a/(r*τ))).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  linarith only [hx,ha']

theorem shift_main (hu : ‖ψ‖ = 1) (hm : Free M) (hl : Layer L r t)
    (p : Sector r τ Z f m) (hy : Blur τ a Y) (he : z ∈ Y)
    (ha : a ≤ r*τ) (hr : R ⊆ shell L t) (S : Finset (Site L)) :
    |rect (bundle ψ M (Relay.delta Z f m z)) S R| ≤
      10^11*(a/(r*τ))*Relay.rankFee L r t (occ ψ R)*√(occ ψ S) := by
  have hh := p.window.1
  have hτ := hy.theta
  have ht := hy.size
  have h₁ (k : Site L) : gap (k+z) k ≤ a/τ :=
    gap_le hτ p.top (hy.shift z he k)
  have h₂ : a/τ ≤ r := (div_le_iff₀ hτ).mpr ha
  have h₃ (k : Site L) : |Relay.step f z k| ≤ 10*(a/(r*τ)) := by
    rw [Relay.step,abs_sub_comm]
    exact (p.inner.2.2 _ _).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h₁ k) (by norm_num)) hh.le).trans_eq (by ring))
  have h₄ (k : Site L) : ∑ i, (Relay.frontDiff Z m z i k)^2 ≤ (10^7*(a/(r*τ)))^2 := by
    have hv := div_le_div_of_nonneg_right (h₁ k) hh.le
    rw [show a/τ/r = a/(r*τ) by ring] at hv
    have hn := gap_nonneg (k+z) k
    exact (Relay.front_diff p.window p.outer k z).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hv (by positivity)) 2)
  rw [Relay.delta,Relay.both_rect]
  have hx := Relay.first hu hm p.window p.outer.1 hr hl.pos hl.tiny hl.le hl.mesh
    (by positivity : 0 ≤ 10*(a/(r*τ))) (fun k (_ : k ∈ S) => h₃ k)
  have hv := Relay.second hu hm p.inner.1
    (fun _ k hn => Relay.active p.window ((h₁ k).trans h₂) hn) hr hl.pos hl.le hl.small
    hl.mesh (by positivity) h₄ (S:=S)
  refine (abs_add_le ..).trans ((add_le_add hx hv).trans ?_)
  rw [←add_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  linarith only [show 0 ≤ a/(r*τ) by positivity]

theorem shift (hu : ‖ψ‖ = 1) (hm : Free M) (hl : Layer L r t)
    (hw : Window r d τ Z f m) (hd : d ≤ τ) (hy : Blur τ a Y) (he : z ∈ Y)
    (ha : a ≤ t) (ht : t ≤ r*τ) (hs : S ⊆ shell L t) (hr : R ⊆ shell L t) :
    |rect (bundle ψ M (translate z (adj Z f m))) S R| ≤
      10^18*(a/(r*τ))*Relay.rankFee L r t (occ ψ R)*√(occ ψ S) := by
  have hτ := hy.theta
  have hh := hl.rpos
  have hx := shift_main hu hm hl hw.toSector hy he (ha.trans ht) hr S
  have hv := shift_right hu hm hl hw.window (arms hw hd).1 (quotients hw).1 hy he ha ht hs hr
  have hw' := shift_left hu hm hl hw.window (arms hw hd).2 (quotients hw).2 hy he ha ht hs hr
  have ha' := hy.size
  rw [split_shift hh hτ]
  apply le_trans (abs_add_le ..)
  rw [abs_div,abs_of_pos (mul_pos hh hτ)]
  refine (add_le_add hx (div_le_div_of_nonneg_right ((abs_add_le ..).trans
    (add_le_add hv hw')) (by positivity))).trans ?_
  unfold Relay.rankFee
  field_simp
  linarith only [show 0 ≤ (√(r*t*volume L)+√(occ ψ R))*√(occ ψ S) by positivity]

theorem drift (hu : ‖ψ‖ = 1) (hm : Free M) (hl : Layer L r t)
    (hw : Window r d τ Z f m) (hd : d ≤ τ) (hy : Blur τ a Y)
    (ha : a ≤ t) (ht : t ≤ r*τ) (hs : S ⊆ shell L t) (hr : R ⊆ shell L t) :
    |rect (bundle ψ M (adj Z f m - smear Y (adj Z f m))) S R| ≤
      10^18*(a/(r*τ))*Relay.rankFee L r t (occ ψ R)*√(occ ψ S) := by
  rw [average hy.pos]
  exact Relay.avg_bound hy.pos (fun _ he => shift hu hm hl hw hd hy he ha ht hs hr)

end Ribbon
end Moat
