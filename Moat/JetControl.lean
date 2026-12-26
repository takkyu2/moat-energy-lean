module

public import Moat.JetDetect

/-! # Squared vector estimates including the constant term in each cell
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Jet
open Moat.Chords Moat.SpanPair Moat.Cloud Moat.Pane Moat.Across Moat.Spectral

variable {L : ℕ} [NeZero L] {k q p l z i : Site L} {x y w : ZMod L}
    {u v ρ τ t r d h A B : ℝ} {Z : Finset (Site L)}
    {f m : Site L → ℝ}

variable {δ : ℝ}


open Moat.Track Moat.Localized Moat.Dual Moat.Aperture
variable {H : ℕ} {Y S R : Finset (Site L)} {P : Site L}
    {W : Site L → Site L → Site L → ℝ}


variable {D E : Site L → Prop} {F J : Site L → ℝ} {q' : Site L}

open Moat.Glide
variable {a b : Ix H}

theorem term_few (hz : Frame r Z) (k q : Site L) :
    Few (8000000*Z.card) (term Z f m k q) := by
  have he := (((hz.few (q+ey L)).sub (hz.few q)).prod (fun _ => (pitch L)⁻¹)).prod
    (fun _ => f k*m q*pull k q)
  change Few _ (fun i => f k*m q*pull k q * dy Z (q-i))
  simpa only [dy,add_sub_right_comm q (ey L),
    ←add_mul,show (4000000:ℝ)+4000000=8000000 by norm_num,div_eq_inv_mul] using he

theorem patch_few (hz : Frame r Z) (P q : Site L) :
    Few (24000000*Z.card) (patched Z f m (P-q) q) := by
  have he := (hz.raw_few f m P q).sum ((term_few (f:=f) (m:=m) hz (P-q) q).sum
    (term_few (f:=f) (m:=m) hz q (P-q)))
  rw [show (24000000:ℝ)*Z.card =
    8000000*Z.card+(8000000*Z.card+8000000*Z.card) by ring]
  simpa only [funext (show ∀ i, patched Z f m (P-q) q i =
    raw Z f m P q i+(term Z f m (P-q) q i+term Z f m q (P-q) i)
    from fun i => by rw [patched,datumAt,sub_add_cancel])] using he

theorem remainder_few (hw : Window r d τ Z f m) (P q : Site L) :
    Few (32000000*Z.card) (remainder Z f m r τ P q) := by
  rw [show (32000000:ℝ)*Z.card = 24000000*Z.card+8000000*Z.card by ring]
  have he := ((patch_few (f:=f) (m:=m) hw.window P q).sub (hw.toSector.few P)).prod
    (fun _ => (√(Z.card:ℝ))⁻¹)
  change Few _ (fun i => patched Z f m (P-q) q i/√(Z.card:ℝ) -
    liftedRaw Z f m r τ P i/√(Z.card:ℝ))
  simpa only [mul_sub,div_eq_inv_mul] using he

theorem component (hw : Window r d τ Z f m) (hs : Scale L h t r d τ δ)
    (hh : Track.Grid L H (δ*t/τ)) (hc : Faces d τ t (P-q) q)
    (ho : Offset H k q) (a b : Ix H) (i : Site L) :
    |Track.diff k a b (fun v => remainder Z f m r τ P v i)| ≤
      10^35*Jet.weight r τ t δ/√(Z.card:ℝ) := by
  have ht := hs.tpos
  have hr := hs.rpos
  have hu := ht.trans_le hs.step
  have hu' := hs.step_le.trans hs.dx
  have hw' := hs.weight_pos
  have hL := hs.tL.trans (mul_le_mul_of_nonneg_right hs.step (Nat.cast_nonneg _))
  have he := patch_smooth hs hw hc i
  have hm : 10^30*(δ*t/τ)/r ≤ 10^35*Jet.weight r τ t δ := by
    rw [show 10^30*(δ*t/τ)/r=10^30*Jet.weight r τ t δ by unfold Jet.weight;ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) hw'.le
  by_cases hx : a.2 = true ∨ b.2 = true
  · unfold remainder
    rw [diff_offset a b hx,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right
      ((cell hh hr hu hu' he (corners hh hL hs.buffer ho) hx).trans hm) (sqrt_nonneg _)
  simp only [not_or,Bool.not_eq_true] at hx
  rw [diff_const k a b hx.1 hx.2,remainder,liftAt,←sub_div,abs_div,
    abs_of_nonneg (sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  have hk : vicinity (r/4) q k := by
    unfold vicinity
    rw [gap_comm]
    linarith only [hh.off ho,hs.buffer,hu]
  have h₀ := he.lip k q hk (by unfold vicinity;rw [gap_zero];positivity)
  have h₁ : Thin (2*t) (P-q) ∧ Thin (2*t) q := by
    rcases hc with h|h
    · exact ⟨h.1,h.2.1⟩
    exact ⟨h.2.1,h.1⟩
  have h₂ := reconstruct hw hs h₁.1 h₁.2 i
  rw [sub_add_cancel] at h₂
  refine (abs_sub_le _ (patched Z f m (P-q) q i) _).trans ((add_le_add h₀ h₂).trans ?_)
  have hv : gap k q ≤ 64*(δ*t/τ) := (gap_comm k q).le.trans (hh.off ho)
  have hd : 10^27*gap k q/r ≤ 64*10^27*Jet.weight r τ t δ :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) hr.le).trans_eq
      (by unfold Jet.weight;ring)
  linarith only [hd,hw']

theorem controlled (hw : Window r d τ Z f m) (hs : Scale L h t r d τ δ)
    (hh : Track.Grid L H (δ*t/τ)) (hc : Faces d τ t (P-q) q)
    (ho : Offset H k q) :
    Control H (remainder Z f m r τ) P k ((10^40*Jet.weight r τ t δ)^2) := by
  intro a b
  have he := (Few.diff (remainder_few hw P) a b k).squares (component hw hs hh hc ho a b)
  refine he.trans ?_
  rw [div_pow,sq_sqrt (Nat.cast_nonneg _),←mul_div_assoc,div_le_iff₀ hw.window.pos]
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) Z.card) (sq_nonneg (Jet.weight r τ t δ))]

open Moat.Prism
variable {ψ : Wave (Site L)} {M : Family L Unit (Site L)}

theorem central (hw : Window r d τ Z f m) (hs : Scale L h t r d τ δ)
    (hy : Blur τ (δ*t) Y) (hS : S ⊆ shell L t) (hR : R ⊆ shell L t)
    (hm : Free M) (hu : ‖ψ‖ = 1) :
    |rect (bundle ψ M (smear Y (Track.mask (remainder Z f m r τ)))) S R| ≤
      10^110*Jet.weight r τ t δ*price ψ h R τ t (δ*t)*√(occ ψ S) := by
  rw [show (10:ℝ)^110*Jet.weight r τ t δ=10^70*(10^40*Jet.weight r τ t δ) by ring]
  exact Jet.estimate hs hy hR hm hu
    (fun _ _ he => (detected hw hs hy hS hR he).1)
    (mul_nonneg (by norm_num) hs.weight_pos.le)
    (fun hh _ _ he _ ho => controlled hw hs hh (detected hw hs hy hS hR he).2 ho)

end Jet
end Moat
