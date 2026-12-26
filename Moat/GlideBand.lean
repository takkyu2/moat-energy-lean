module

public import Moat.GlideRate

/-! # Shell-wise comparison of a blurred vector of transverse pairs and its total-momentum extension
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

variable {h w : ℝ} {m : ℕ}


def source (Z : Finset (Site L)) (f g : Site L → ℝ) : VectorMask L Unit (Site L) :=
  Track.mask (scene Z f g)

omit [NeZero L] in
theorem source_value (Z : Finset (Site L)) (f g : Site L → ℝ)
    (i k q : Site L) :
    source Z f g () i k q = Pane.pair Z f g k q i := by
  rw [source,Track.mask,scene_pair,add_sub_cancel_right]

theorem core_value (Z : Finset (Site L)) (f g : Site L → ℝ) (r τ : ℝ) :
    source Z f g - Lens.raw (liftAt Z f g r τ) = Track.mask (core Z f g r τ) := rfl

theorem low (p : Sector r τ Z f g) (hψ : State rep N ψ) (hm : Free M)
    (hh : 0 < h) (hl : 1 ≤ t*L) (hht : h ≤ t) (ht : t ≤ r*τ)
    (ht' : 10^4*t ≤ τ^2) (hj : t ≤ 4^j*h) :
    Side.Charged (bundle ψ M (smear (tiles L τ t) (source Z f g) - target Z f g r τ h))
      ψ (shell L t) (10^123*t*speed L N j r τ) := by
  have hu := hh.trans_le hht
  have hτ := p.pos
  have hr := p.window.1
  have hx := moves p hψ hm hu hl hh hht le_rfl ht' j hj
  have ha : Side.Charged (bundle ψ M (smear (tiles L τ t) (source Z f g) - target Z f g r τ t))
      ψ (shell L t) (10^122*t*speed L N j r τ) := by
    rw [target,←smear_sub,core_value]
    intro S R hs hR
    exact (central p (tiles_blur hτ p.top hu (by linarith)) le_rfl ht' ht hl hs hR hm hψ.unit).trans
      (small_fare hψ hr hτ hu ht)
  refine (ha.gap hx).increase ?_
  linarith only [running_le (L:=L) (N:=N) (j:=j) hτ hr hu ht,
    mul_nonneg hu.le (speed_pos L N j hr hτ)]

theorem high (p : Sector r τ Z f g) (hψ : State rep N ψ) (hm : Free M)
    (hh : 0 < h) (hl : 1 ≤ t*L) (hha : h ≤ a) (hat : a ≤ t)
    (ha : a ≤ r*τ) (ha' : r*τ ≤ 4*a)
    (ht' : 10^4*a ≤ τ^2) (hj : a ≤ 4^j*h) :
    Side.Charged (bundle ψ M (target Z f g r τ h))
      ψ (shell L t) (10^109*t*speed L N j r τ) := by
  have hv := hh.trans_le hha
  have ht := hv.trans_le hat
  have hτ := p.pos
  have hr := p.window.1
  have hx := moves p hψ hm ht hl hh hha hat ht' j hj
  intro S R hs hR
  have hu : |rect (bundle ψ M (target Z f g r τ a)) S R| ≤
      10^72*t*speed L N j r τ*√(occ ψ S) :=
    (outer p (tiles_blur hτ p.top hv (by linarith)) hat ht' hl hs hR hm hψ.unit).trans
      (big_fare hψ hr hτ ht hv ha')
  have he := hx _ _ hs hR
  rw [rect_bundle_sub,abs_sub_comm] at he
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans he)).trans ?_
  refine (add_le_add le_rfl hu).trans ?_
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
  linarith only [running_le (L:=L) (N:=N) (j:=j) hτ hr ht ha,
    mul_nonneg ht.le (speed_pos L N j hr hτ)]

end Glide
end Moat
