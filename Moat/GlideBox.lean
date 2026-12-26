module

public import Moat.SpanReach

/-! # Anisotropic momentum translations with sharp cardinality on the periodic mesh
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


structure Blur (τ a : ℝ) (Y : Finset (Site L)) : Prop where
  theta : 0 < τ
  top : τ ≤ 1
  size : 0 < a
  small : a ≤ τ^2
  area : a^2*volume L/(1024*τ) ≤ (Y.card:ℝ)
  shift : ∀ z ∈ Y, ∀ k, SpanPair.dist τ (k+z) k ≤ a

theorem Blur.pos (h : Blur τ a Y) : 0 < (Y.card:ℝ) := by
  have := h.theta
  have := h.size
  have := volume_pos L
  exact lt_of_lt_of_le (by positivity) h.area

def tiles (L : ℕ) (τ a : ℝ) := segment L (a/4) ×ˢ segment L (a/(4*τ))

theorem tiles_blur (h : 0 < τ) (h' : τ ≤ 1) (ha : 0 < a) (ha' : a ≤ τ^2) :
    Blur τ a (tiles L τ a) := by
  have hu : a ≤ τ := ha'.trans (by nlinarith)
  obtain ⟨hm,hx⟩ := segment_size (L:=L) (by positivity : 0 < a/4) (by linarith)
  obtain ⟨hn,hy⟩ := segment_size (L:=L) (by positivity : 0 < a/(4*τ))
    ((div_le_iff₀ (by positivity)).mpr (by linarith))
  refine ⟨h,h',ha,ha',?_,?_⟩
  · rw [tiles,card_product,Nat.cast_mul]
    exact le_trans (le_of_eq (by unfold volume;ring))
      (mul_le_mul hm hn (by positivity) (Nat.cast_nonneg _))
  intro z hz k
  have he (x z : ZMod L) (t : ℝ) (ht : |angle z| ≤ t) : stepDist (x+z) x ≤ 2*t := by
    rw [stepDist,two_mul]
    exact add_le_add ((trig_step ..).1.trans ht) ((trig_step ..).2.trans ht)
  exact (add_le_add (he k.1 _ _ (hx z.1 (mem_product.mp hz).1))
    (mul_le_mul_of_nonneg_left (he k.2 _ _ (hy z.2 (mem_product.mp hz).2)) h.le)).trans_eq
    (by field_simp;ring)

omit [NeZero L] in
theorem Blur.minus (h : Blur τ a Y) (hz : z ∈ Y) (k : Site L) :
    SpanPair.dist τ (k-z) k ≤ a := by
  rw [dist_comm]
  simpa using h.shift z hz (k-z)

omit [NeZero L] in
theorem Blur.near (h : Blur τ a Y) (hz : z ∈ Y) (ha : a ≤ t) (ha' : a ≤ τ^2/200)
    (hk : Thin t k) (hq : Thin t q) :
    Nearby τ t (k+q+z) q :=
  ⟨k,hk,hq,(h.shift z hz _).trans (ha.trans (by linarith [h.size])),
    (h.shift z hz _).trans ha'⟩

end Glide
end Moat
