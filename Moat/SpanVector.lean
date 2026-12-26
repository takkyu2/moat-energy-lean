module

public import Moat.SpanData

/-! # Square-summable lifts of the vector of packet coefficients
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


def liftedRaw (Z : Finset (Site L)) (f g : Site L → ℝ) (r τ : ℝ) (P i : Site L) :=
  prolong τ (factor r τ) (datumAt Z f g i) P

def liftAt (Z : Finset (Site L)) (f g : Site L → ℝ) (r τ : ℝ) (P i : Site L) :=
  liftedRaw Z f g r τ P i / √(Z.card:ℝ)

theorem Sector.range_raw (h : Sector r τ Z f g) (P i : Site L) :
    0 ≤ liftedRaw Z f g r τ P i ∧ liftedRaw Z f g r τ P i ≤
      datumAt Z f g i (closest τ P).1 (closest τ P).2 :=
  (h.consistent i).support h.pos.le h.coef.le P

theorem Sector.few (h : Sector r τ Z f g) (P : Site L) :
    Few (8000000*Z.card) (liftedRaw Z f g r τ P) := by
  let k := (closest τ P).1
  let q := (closest τ P).2
  refine le_trans ((Nat.cast_le (α:=ℝ)).mpr (card_le_card ?_)) (h.window.raw_few f g (k+q) q)
  intro i hi
  have hh := h.range_raw P i
  exact mem_filter.mpr ⟨mem_univ _,fun hn => (mem_filter.mp hi).2
    (le_antisymm (hh.2.trans (le_of_eq hn)) hh.1)⟩

theorem Sector.norm (h : Sector r τ Z f g) (P : Site L) :
    ∑ i, (liftAt Z f g r τ P i)^2 ≤ 4 := by
  let k := (closest τ P).1
  let q := (closest τ P).2
  refine le_trans (sum_le_sum ?_) (scene_sum h.window h.inner h.outer (k+q) q)
  intro i _
  have hh := h.range_raw P i
  exact pow_le_pow_left₀ (div_nonneg hh.1 (sqrt_nonneg _))
    (div_le_div_of_nonneg_right hh.2 (sqrt_nonneg _)) 2

theorem normalized (hz : Frame r Z) (hf : Few (8000000*Z.card) f)
    (hg : Few (8000000*Z.card) g) (he : ∀ i, |f i-g i| ≤ 2*factor r τ*a) :
    ∑ i, (f i/√(Z.card:ℝ)-g i/√(Z.card:ℝ))^2 ≤ 10^68*(a/(r*τ))^2 := by
  simp only [←sub_div,div_pow,sq_sqrt (Nat.cast_nonneg _),←sum_div]
  rw [div_le_iff₀ hz.pos,←div_pow]
  refine ((hf.sub hg).squares he).trans ?_
  rw [show 2*factor r τ*a = (2*10^30)*(a/(r*τ)) by unfold factor;ring,mul_pow]
  linarith only [show 0 ≤ Z.card*(a/(r*τ))^2 by positivity]

theorem Sector.increment (h : Sector r τ Z f g) (P Q : Site L) :
    ∑ i, (liftAt Z f g r τ P i-liftAt Z f g r τ Q i)^2 ≤
      10^68*(dist τ P Q/(r*τ))^2 :=
  normalized h.window (h.few P) (h.few Q)
    (fun i => prolong_lip h.pos.le h.coef.le (datumAt Z f g i) P Q)

theorem Sector.error (h : Sector r τ Z f g) (P q : Site L) :
    ∑ i, (Pane.error Z f g (liftAt Z f g r τ) P q i)^2 ≤
      10^68*(radius (P-q) q/(r*τ))^2 := by
  refine normalized h.window (h.window.raw_few f g P q) (h.few P) ?_
  intro i
  have he := (h.consistent i).error h.pos.le h.coef.le (P-q) q
  rwa [datumAt,sub_add_cancel] at he

end SpanPair
end Moat
