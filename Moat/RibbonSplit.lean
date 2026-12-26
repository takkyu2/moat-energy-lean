module

public import Moat.RibbonBounds

/-! # Exact splitting of the two signed radial terms and their translates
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


abbrev Mask (L : ℕ) := VectorMask L Unit (Site L)

def join (f : Site L → ℝ) (F : Site L → Site L → ℝ) := Relay.both f f F F

def adj (Z : Finset (Site L)) (f m : Site L → ℝ) : Mask L :=
  fun _ i k q => patched Z f m k q i/√(Z.card:ℝ)

def right (Z : Finset (Site L)) (f m : Site L → ℝ) (r τ : ℝ) : Mask L :=
  join f (paid (tip r Z (quotient m τ)))

def left (Z : Finset (Site L)) (f m : Site L → ℝ) (r τ : ℝ) : Mask L :=
  join (tick (signed f)) (tip r Z (signed (quotient m τ)))

def translate (z : Site L) (W : Mask L) : Mask L :=
  fun u i k q => W u i k q-W u i (k+z) q

theorem corrected (Z : Finset (Site L)) (f m : Site L → ℝ) (r τ : ℝ) :
    adj Z f m - Lens.raw (liftAt Z f m r τ) = Track.mask (remainder Z f m r τ) := by
  funext u i k q
  simp only [Pi.sub_apply,adj,Track.mask,remainder,Lens.raw,add_sub_cancel_right]

omit [NeZero L] in
theorem split_term (hr : 0 < r) (ht : 0 < τ) (Z : Finset (Site L))
    (f m : Site L → ℝ) (u : Unit) (i k q : Site L) :
    adj Z f m u i k q = source Z f m u i k q +
      (right Z f m r τ u i k q + left Z f m r τ u i k q)/(r*τ) := by
  have he : source Z f m u i k q = datumAt Z f m i k q /√(Z.card:ℝ) := rfl
  rw [he,adj,patched]
  simp only [right,left,join,Relay.both,tick,signed,quotient,paid,tip,term,pull,
    numerator,Jet.normal]
  field_simp
  ring

omit [NeZero L] in
theorem translate_join (z : Site L) (f : Site L → ℝ) (F : Site L → Site L → ℝ) :
    translate z (join f F) = Relay.both (Relay.step f z) f (stepVec F z) F := by
  funext u i k q
  simp only [translate,join,Relay.both,Relay.step,stepVec]
  ring

omit [NeZero L] in
theorem translate_source (z : Site L) (Z : Finset (Site L)) (f m : Site L → ℝ) :
    translate z (source Z f m) = Relay.delta Z f m z := by
  funext u i k q
  cases u
  simp only [translate,source_value,Pane.pair,Relay.delta,Relay.both,Relay.step,Relay.frontDiff]
  ring

variable {U V W X : Mask L}

theorem rect_sum (M : Family L Unit (Site L)) (ψ : Wave (Site L)) (S R : Finset (Site L))
    (he : ∀ u i k q, W u i k q = X u i k q + (U u i k q+V u i k q)/b) :
    rect (bundle ψ M W) S R = rect (bundle ψ M X) S R +
      (rect (bundle ψ M U) S R + rect (bundle ψ M V) S R)/b := by
  simp only [rect,bundle,he,add_mul,sum_add_distrib,div_mul_eq_mul_div,←sum_div]

theorem split_rect (hr : 0 < r) (ht : 0 < τ) (M : Family L Unit (Site L))
    (ψ : Wave (Site L)) (Z : Finset (Site L)) (f m : Site L → ℝ) (S R : Finset (Site L)) :
    rect (bundle ψ M (adj Z f m)) S R = rect (bundle ψ M (source Z f m)) S R +
      (rect (bundle ψ M (right Z f m r τ)) S R +
        rect (bundle ψ M (left Z f m r τ)) S R)/(r*τ) :=
  rect_sum M ψ S R (split_term hr ht Z f m)

theorem split_shift (hr : 0 < r) (ht : 0 < τ) (M : Family L Unit (Site L))
    (ψ : Wave (Site L)) (Z : Finset (Site L)) (f m : Site L → ℝ) (S R : Finset (Site L))
    (z : Site L) :
    rect (bundle ψ M (translate z (adj Z f m))) S R =
      rect (bundle ψ M (Relay.delta Z f m z)) S R +
        (rect (bundle ψ M (translate z (right Z f m r τ))) S R +
          rect (bundle ψ M (translate z (left Z f m r τ))) S R)/(r*τ) := by
  rw [←translate_source]
  apply rect_sum
  intro u i k q
  simp only [translate,split_term hr ht Z f m]
  ring

omit [NeZero L] in
theorem average (hy : 0 < (Y.card:ℝ)) (W : Mask L) :
    W - smear Y W = fun u i k q => (∑ z ∈ Y, translate z W u i k q)/Y.card := by
  funext u i k q
  simp only [Pi.sub_apply,smear_value,translate,sum_sub_distrib,sum_const,nsmul_eq_mul]
  field_simp

end Ribbon
end Moat
