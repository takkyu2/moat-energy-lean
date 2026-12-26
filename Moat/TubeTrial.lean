module

public import Moat.TubeColumn

/-! # From the two continuum truncations to a canonical upper estimate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Tube
open Moat.Contour
variable {B : ℕ} [NeZero B] {i j : ZMod B}
    {e : Arc} {z u v x y t β δ K r a b w M : ℝ}

open Atlas
variable {τ : ℝ}

def retainI (r : ℝ) := r^3 * phaseI

def coeff (δ M I : ℝ) := (Scatter.ceiling δ + 10*colWidth δ M)/I

theorem retainI_pos (hr : 0 < r) : 0 < retainI r :=
  mul_pos (by positivity) phaseI_pos

theorem coeff_pos {I : ℝ} (hd : 0 < δ) (hm : 0 < M) (ho : 0 < I) :
    0 < coeff δ M I := by
  have hs := Scatter.ceiling_pos hd
  have := colWidth_pos hd hm
  unfold coeff
  positivity

theorem large_cap {I W : ℝ} (hd : 0 < δ) (hm : 0 < M) (ho : 0 < I) (hw : 0 < W) :
    Scatter.ceiling δ/(W*I) ≤ coeff δ M I / W := by
  unfold coeff
  have := colWidth_pos hd hm
  field_simp
  linarith

theorem small_cap {I W h : ℝ} (B : ℕ) [NeZero B]
    (hd : 0 < δ) (hm : 0 < M) (ho : 0 < I) (hw : 0 < W) (hh : W ≤ h) :
    colWidth δ M/I/B*(10/(B*h)) ≤ (coeff δ M I / W)/volume B := by
  have hb : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos B
  have hp := hw.trans_le hh
  have hc := colWidth_pos hd hm
  have hz := Scatter.ceiling_pos hd
  unfold coeff volume
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hh hc.le]

open Moat.Scatter in
theorem trial {W C D h L n A J G v : ℝ} {R : ℕ} (u : Repulsion)
    (s : Frame B β K r τ M w) (s' : Frame B β K r τ M W)
    (p : Scatter.Range B r K (margin β) C τ (M*w) h D)
    (hK : r*π ≤ ∫ z in cut K, profile z)
    (hβ : r*phaseI ≤ π * ∑ e : Arc, ∫ z in core β, integrand e z)
    (hL : r*L ≤ 2*log (D/(4*h))) (hl : 4*π ≤ r^4*L)
    (ha : 0 < a) (hc : 1 ≤ b) (ht : 0 ≤ t)
    (ht' : (1+a)*t^2/(r^4*L) ≤ b*w^2)
    (hU : M*W ≤ h) (hr : 0 < R) (hb : 2*R ≤ B)
    (hA : localBound (margin β) h w (retainI r) (coeff (margin β) M (retainI r)/W) t ≤ A^2)
    (hA' : 0 ≤ A)
    (hJ : pairBound (margin β) h w (retainI r) (coeff (margin β) M (retainI r)/W) t ≤ J^2)
    (hJ' : 0 ≤ J)
    (hG : energyBound C a b w (retainI r) (coeff (margin β) M (retainI r)/W) t ≤ G^2)
    (hG' : 0 ≤ G)
    (h₀ : 0 < n) (h₁ : n < 1) (hs : 4*(Duet.overhead B A * A) ≤ t)
    (hmass : n + Duet.loss R B t A J ≤ (t-4*(Duet.overhead B A * A))^2) (hv : 0 < v) :
    reduced u n ≤ (1+9/v)*Duet.cost R B A G + (9+v)*Duet.loss R B t A J := by
  have ho := retainI_pos s.rho
  have he := s.mpos
  have hcol := colWidth_pos s.pos he
  exact p.trial u hK hL hl ha s.thickness hc ht ht' ho (s.total hK hβ) s'.thickness hU
    (s'.total hK hβ) (large_cap s.pos he ho s'.thickness) (by positivity)
    (small_cap B s.pos he ho s'.thickness
      ((le_mul_of_one_le_left s'.thickness.le s.wide).trans hU))
    (s.column ho) hr hb hA hA' hJ hJ' hG hG' h₀ h₁ hs hmass hv

end Tube
end Moat
