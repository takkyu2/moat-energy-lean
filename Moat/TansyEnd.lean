module

public import Moat.TansyLand
public import Moat.WrenResponse

/-! # Displacement weight sampled and averaged at either signed tip
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tansy
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Axial
variable {L : ℕ} [NeZero L] {n : ℕ} {I : Type} [Fintype I]
    {k p q P ζ j : Site L} {o i : Bool} {X Z : Finset (Site L)}
    {t d r C u v R w σ θ e : ℝ} {φ : Momentum → ℝ}
local notation "𝑱" => Bool × Label L
local notation "𝜇" => distribution X n
local notation "𝛥" => (2*(n:ℝ)*u)

open Contour LZ Tiles


def raw (w : ℝ) (φ : Momentum → ℝ) (o i : Bool) (P : Site L) :=
  Offset.endpoint w φ (Balsa.spin L o i (-P))

def displacement (X : Finset (Site L)) (n : ℕ) (w : ℝ) (φ : Momentum → ℝ)
    (o i : Bool) := level X (raw w φ o i) n

omit [NeZero L] in
theorem bounded (hd : Offset.Tame C φ) (w : ℝ) (o i : Bool) (P : Site L) :
    |raw w φ o i P| ≤ C := hd.bound _

theorem small (hw : 0 < w) (hd : Offset.Tame C φ) (h : C*w ≤ 1)
    (hk : raw w φ o i P ≠ 0) : gap P 0 ≤ 4*(C*w) := by
  have he := (Offset.gap_land _).trans
    (mul_le_mul_of_nonneg_left (location hw hd h hk).1 (by norm_num : (0:ℝ) ≤ 4))
  rwa [turn_zero,Cloud.gap_neg] at he

theorem support (hw : 0 < w) (hd : Offset.Tame C φ) (h : C*w ≤ 1)
    (hx : 0 < (X.card:ℝ)) (hu : ∀ k ∈ X, gap k 0 ≤ u)
    (hk : displacement X n w φ o i P ≠ 0) :
    gap P 0 ≤ 4*(C*w)+𝛥 := by
  by_contra! hh
  refine hk (level_same hx hu ?_)
  intro p hp
  by_contra he
  linarith only [small hw hd h he,hp,gap_tri P p 0,gap_comm p P,hh]

theorem change (hw : 0 < w) (hd : Offset.Tame C φ) (h : C*w ≤ 1)
    (hx : 0 < (X.card:ℝ)) (hu : ∀ k ∈ X, gap k 0 ≤ u) (n : ℕ) (o i : Bool) (P : Site L) :
    |displacement X n w φ o i P-raw w φ o i P| ≤
    C*(w⁻¹*(12*(2*(2*(n:ℝ)*u)))) := by
  rw [displacement,integrate]
  refine Wren.mean (nonnegative X n) (probability hx n) ?_
  intro a ha
  have hg := Tray.width hu ha
  have hb : gap (Balsa.spin L o i (-a)) 0 ≤ 2*n*u := by rwa [turn_zero,Cloud.gap_neg]
  refine (distance hw hd h (Balsa.spin L o i (-(P+a))) (Balsa.spin L o i (-P))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hd.one)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [neg_add,map_add,gap_comm]
  exact Patchwork.shift_size hb _

theorem regular (hd : Offset.Tame C φ) (hu : 0 < u) (hu' : u ≤ 1) (he : 0 < d)
    (hh : 64 ≤ d*(u*L)) (n : ℕ) (w : ℝ) (o i : Bool) :
    Soft d (C^2) n (displacement (Cloud.part L u) n w φ o i) :=
  soften hu hu' he hh (fun P => sq_le_sq.mpr ((bounded hd w o i P).trans (le_abs_self _))) n

end Tansy
end Moat
