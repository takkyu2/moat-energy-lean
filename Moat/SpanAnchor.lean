module

public import Moat.SpanVector

/-! # Common momentum support of a lift and its first translates
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace SpanPair
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


open Moat.Track
variable {H : ℕ} {u : ℝ} {P i : Site L} {x y : Ix H}

open Moat.Opposite
variable {k' l' : Site L} {τ w a b : ℝ}


open Moat.Pane
variable {Q : Site L}


theorem Sector.closest_bound (h : Sector r τ Z f g) (hn : liftAt Z f g r τ Q i ≠ 0) :
    Either τ (closest τ Q).1 (closest τ Q).2 ∧
    costTo τ Q (closest τ Q) ≤ τ^2/10000 := by
  have hu : liftedRaw Z f g r τ Q i ≠ 0 := fun he => hn (by rw [liftAt,he,zero_div])
  have hy := h.range_raw Q i
  have hp := lt_of_le_of_ne hy.1 (Ne.symm hu)
  refine ⟨h.active (hp.trans_le hy.2).ne',?_⟩
  let w := winner τ (factor r τ) (datumAt Z f g i) Q
  have hh : 0 < merit τ (factor r τ) (datumAt Z f g i) Q w :=
    (lt_max_iff.mp hp).resolve_right (lt_irrefl _)
  have he : 0 ≤ costTo τ Q w := add_nonneg (radius_nonneg ..) (dist_nonneg h.pos.le ..)
  have hx : factor r τ * costTo τ Q (SpanPair.closest τ Q) ≤ 2 := by
    unfold merit at hh
    linarith only [hh,(h.range i w.1 w.2).2,mul_nonneg h.coef.le he]
  have ht := h.pos
  have hr := h.window.1
  rw [factor] at hx
  field_simp at hx
  linarith only [mul_le_mul_of_nonneg_right h.small ht.le,hx,sq_nonneg τ]

omit [NeZero L] in
theorem to_anchor (he : Either τ k l)
    (hk : height k ≤ 100*t) (hl : height l ≤ 100*t)
    (hk' : height k ≤ τ^2) (hl' : height l ≤ τ^2)
    (hp : dist τ P (k+l) ≤ 50*t) (hp' : dist τ P (k+l) ≤ τ^2/200) :
    Anchor τ t P := by
  rcases he with h|h
  · exact ⟨k,l,⟨hk,hl,hk',hl',h⟩,hp,hp'⟩
  rw [add_comm k l] at hp hp'
  exact ⟨l,k,⟨hl,hk,hl',hk',h⟩,hp,hp'⟩

theorem Sector.anchor (h : Sector r τ Z f g) (hn : liftAt Z f g r τ Q i ≠ 0)
    (ha : dist τ P Q ≤ t) (ha' : dist τ P Q ≤ τ^2/10000)
    (hk : Thin t k) (hl : Thin t q) (hp : dist τ P (k+q) ≤ 10*t) :
    Anchor τ t P := by
  obtain ⟨he,he'⟩ := h.closest_bound hn
  have hb := closest_le τ Q (k,q)
  have hh := dist_tri h.pos.le Q P (k+q)
  rw [dist_comm τ Q P] at hh
  have ht : costTo τ Q (closest τ Q) ≤ 13*t := by
    change height k ≤ t at hk
    change height q ≤ t at hl
    change _ ≤ height k+height q+dist τ Q (k+q) at hb
    linarith only [hb,hh,hp,hk,hl,ha]
  let p := (closest τ Q).1
  let v := (closest τ Q).2
  change Either τ p v at he
  change height p+height v+dist τ Q (p+v) ≤ _ at he' ht
  refine to_anchor he ?_ ?_ ?_ ?_ ?_ ?_ <;>
    linarith only [he',ht,dist_nonneg h.pos.le Q (p+v),height_nonneg p,height_nonneg v,
      dist_tri h.pos.le P Q (p+v),ha,ha',sq_nonneg τ]

end SpanPair
end Moat
