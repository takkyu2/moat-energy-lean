module

public import Moat.FacetLow

/-! # An isotropic box and a slanted one obey common two-scale estimates
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Facet

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {M : Family L (CenterIndex d) (CenterIndex d)}
variable {w : ℝ} {i j : CenterIndex d} {k' l' : Site L}
variable {m n : ℕ} {G : ℕ → ℝ}
open Moat.Crest

structure Shape (h a : ℝ) (Z : Finset (Site L)) : Prop where
  cover : ∃ Y, Buffer Z Y
  close : ∀ z ∈ Z, ∀ k, gap (k+z) k ≤ 4*a
  area : h^2*𝑉 ≤ 10^22*(Z.card:ℝ)

theorem square_shape (hz : Padded h Z) (hh : 0 < h) (ha : h ≤ a) :
    Shape h a Z := by
  refine ⟨hz.2,fun z hx k => (gap_tiny k (hz.1.2.1 z hx)).trans (by linarith),?_⟩
  have he := (sqrt_le_iff.mp hz.1.2.2).2
  have hp := hz.1.1
  field_simp at he
  linarith only [he,hp]

theorem slant_shape (hm : Slant.FitsWidth L h m) (hn : Slant.FitsWidth L a n)
    (ha : h ≤ a) (hu : 0 ≤ u) (hu' : u ≤ 4) :
    Shape h a (Slant.box L u m n) := by
  refine ⟨⟨_,Slant.buffer hu hm.le hn.le hm.count hn.count⟩,
    fun z hx k => (Slant.gap_le hm hn hu hu' hx k).trans (by linarith [hn.pos]),?_⟩
  rw [sq]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hm.pos.le) (volume_pos L).le).trans
    (Slant.area hm hn u)

theorem shift_gap (hσ : σ^2 = 1) (hd : 0 < d) (hd' : d ≤ 1/1000)
    {r : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t)
    (hk : Thin (3*t) k) (hl : Thin t l) {z : Site L} (hz : ∀ l, gap (l+z) l ≤ 4*r) :
    (∑ i, ∑ j, |liftedMask L σ d i j k l - liftedMask L σ d i j (k+z) l|) ≤
      envelope d t r k l := by
  refine (count_err (fun i j => liftedMask L σ d i j k l)
    (fun i j => liftedMask L σ d i j (k+z) l) (count_lifted hd hd' hσ k l)
    (count_lifted hd hd' hσ (k+z) l) (show 0 ≤ envelope d t r k l /100
      from div_nonneg (envelope_pos hd hd' hr ..) (by norm_num)) (fun i j => ?_)).trans_eq (by ring)
  have hg : gap (k+l) (k+z+l) ≤ 16*r := by
    rw [add_right_comm k z l,gap_comm]
    exact (hz _).trans (by linarith)
  have ht := hr.trans hrt
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100),mul_comm]
  refine offset (u:=point i) (v:=point j) hd hd' hr ?_ ?_ ?_
  · exact ((abs_sub ..).trans (add_le_add
      (lifted_bound hσ hd hd' i j k l) (lifted_bound hσ hd hd' i j (k+z) l))).trans_eq (by norm_num)
  · exact (extend_lip (rate_pos hd _ _).le _ _ _).trans ((mul_le_mul_of_nonneg_left hg
      (mul_nonneg (by norm_num) (rate_pos hd _ _).le)).trans_eq (by ring))
  intro hn ht'
  by_cases hx : liftedMask L σ d i j k l ≠ 0
  · exact supported hσ hd (widen hd' t) (upper ..) (good i) (good j) ht ht' hk hl
      (by rw [gap_zero];positivity : gap (k+l) (k+l) ≤ 32*t) hx
  have hh : liftedMask L σ d i j (k+z) l ≠ 0 := by
    intro hy
    rw [not_ne_iff.mp hx,hy,sub_zero] at hn
    contradiction
  exact supported hσ hd (widen hd' t) (upper ..) (good i) (good j) ht ht' hk hl
    (by linarith : gap (k+l) (k+z+l) ≤ 32*t) hh

end Facet
end Moat
