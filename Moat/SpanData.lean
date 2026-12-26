module

public import Moat.SpanCover
public import Moat.SpanExtend
public import Moat.PaneMove

/-! # The symmetrized window satisfies the anisotropic consistency condition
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


structure Sector (r τ : ℝ) (Z : Finset (Site L)) (f g : Site L → ℝ) : Prop where
  window : Frame r Z
  inner : Tame r f
  outer : Tame r g
  small : r ≤ τ
  top : τ ≤ 1
  crossing : ∀ k l, f k ≠ 0 → g l ≠ 0 → Cross τ k l

theorem Sector.pos (h : Sector r τ Z f g) : 0 < τ := h.window.1.trans_le h.small

def datumAt (Z : Finset (Site L)) (f g : Site L → ℝ) (i k l : Site L) :=
  raw Z f g (k+l) l i

omit [NeZero L] in
theorem unfold_datum (Z : Finset (Site L)) (f g : Site L → ℝ) (i k l : Site L) :
    datumAt Z f g i k l =
      f k*g l*Pane.kernel Z (l-i) + f l*g k*Pane.kernel Z (k-i) := by
  simp only [datumAt,raw,beam,angular,add_sub_cancel_right,add_sub_cancel_left]

omit [NeZero L] in
theorem datum_flip (Z : Finset (Site L)) (f g : Site L → ℝ) (i k l : Site L) :
    datumAt Z f g i k l = datumAt Z f g i l k := by
  rw [unfold_datum,unfold_datum,add_comm]

theorem Sector.range (h : Sector r τ Z f g) (i k l : Site L) :
    0 ≤ datumAt Z f g i k l ∧ datumAt Z f g i k l ≤ 2 := by
  have he (k l : Site L) :
      0 ≤ f k*g l*Pane.kernel Z (l-i) ∧ f k*g l*Pane.kernel Z (l-i) ≤ 1 := by
    have hf := h.inner.1 k
    have hg := h.outer.1 l
    have hz := soften_unit Z (base_unit Z) 3 (l-i)
    exact ⟨mul_nonneg (mul_nonneg hf.1 hg.1) hz.1,
      (mul_le_of_le_one_right (mul_nonneg hf.1 hg.1) hz.2).trans
      ((mul_le_of_le_one_right hf.1 hg.2).trans hf.2)⟩
  rw [unfold_datum]
  constructor <;> linarith only [he k l,he l k]

theorem Sector.active (h : Sector r τ Z f g) (hn : datumAt Z f g i k l ≠ 0) :
    Either τ k l := by
  rw [unfold_datum] at hn
  by_cases he : f k*g l = 0
  · rw [he,zero_mul,zero_add] at hn
    exact Or.inr (h.crossing _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
      (right_ne_zero_of_mul (left_ne_zero_of_mul hn)))
  exact Or.inl (h.crossing _ _ (left_ne_zero_of_mul he) (right_ne_zero_of_mul he))

def factor (r τ : ℝ) := 10^30/(r*τ)

theorem Sector.coef (h : Sector r τ Z f g) : 0 < factor r τ :=
  div_pos (by norm_num) (mul_pos h.window.1 h.pos)

theorem Sector.traced (h : Sector r τ Z f g) (hc : Cross τ k l)
    (hk : Thin t k) (hl : Thin t l) (hk' : Thin t k') (hl' : Thin t l')
    (hp : dist τ (k+l) (k'+l') ≤ t) (i : Site L) :
    |datumAt Z f g i k l - datumAt Z f g i k' l'| ≤ factor r τ*t := by
  have ht := (dist_nonneg h.pos.le ..).trans hp
  have hr := h.window.1
  have hτ := h.pos
  by_cases he : 10^24*t ≤ τ^2
  · have hh {v z : Site L} (hx : gap k v + gap l z ≤ 10^22*t/τ) :
        |datumAt Z f g i k l - datumAt Z f g i v z| ≤ factor r τ*t := by
      refine (raw_move h.window h.inner h.outer k l v z i).trans
        ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num)) hr.le).trans ?_)
      rw [factor]
      field_simp
      linarith only [ht]
    rcases compatible hc hτ ht he hk hl hk' hl' hp with hx|hx
    · exact hh hx
    rw [datum_flip Z f g i k' l']
    exact hh hx
  have hb : 2 ≤ factor r τ*t := by
    rw [factor]
    field_simp
    linarith only [he,ht,mul_le_mul_of_nonneg_right h.small hτ.le]
  exact abs_le.mpr (by constructor <;> linarith only [h.range i k l,h.range i k' l',hb])

theorem Sector.consistent (h : Sector r τ Z f g) (i : Site L) :
    Consistent τ (factor r τ) (datumAt Z f g i) := by
  have he (k l k' l' : Site L) :
      datumAt Z f g i k l-datumAt Z f g i k' l' ≤
        factor r τ*(radius k l+radius k' l'+dist τ (k+l) (k'+l')) := by
    let t := radius k l+radius k' l'+dist τ (k+l) (k'+l')
    have hp : dist τ (k+l) (k'+l') ≤ t :=
      le_add_of_nonneg_left (add_nonneg (radius_nonneg ..) (radius_nonneg ..))
    have ht := (dist_nonneg h.pos.le ..).trans hp
    by_cases hn : datumAt Z f g i k l = 0
    · rw [hn]
      exact (sub_nonpos.mpr (h.range ..).1).trans (mul_nonneg h.coef.le ht)
    have hh : Thin t k ∧ Thin t l ∧ Thin t k' ∧ Thin t l' := by
      change height k ≤ t ∧ height l ≤ t ∧ height k' ≤ t ∧ height l' ≤ t
      unfold t radius
      refine ⟨?_,?_,?_,?_⟩ <;> linarith only [height_nonneg k,height_nonneg l,
        height_nonneg k',height_nonneg l',dist_nonneg h.pos.le (k+l) (k'+l')]
    obtain ⟨hk,hl,hk',hl'⟩ := hh
    rcases h.active hn with hc|hc
    · exact (abs_le.mp (h.traced hc hk hl hk' hl' hp i)).2
    rw [datum_flip Z f g i k l]
    rw [add_comm k l] at hp
    exact (abs_le.mp (h.traced hc hl hk hk' hl' hp i)).2
  refine ⟨fun k l => (h.range ..).1,fun k l k' l' => abs_le.mpr ⟨?_,he ..⟩⟩
  have hh := he k' l' k l
  rw [dist_comm,add_comm (radius k' l')] at hh
  linarith only [hh]

end SpanPair
end Moat
