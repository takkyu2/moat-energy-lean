module

public import Moat.PollenRadial
public import Moat.PollenDouble

/-! # The angular contribution to the trimer mass
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Pollen
open Contour Chords Fiber Ribbon Offset Tiles Bristle
open Shear hiding Arc
open LZ
variable {L : ℕ} [NeZero L] {i j p q k l : Site L}
    {x a w s t r δ b u m A β Z₀ C v ε : ℝ} {d : Momentum → ℝ}
    {T U : Duet.Kernel L} {f g : Site L → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
local notation "𝑫" => TripleSquare.dispersion (Tiles.mass w)
local notation "𝓖" => TripleSquare.legs 𝑺 𝑫
local notation "𝓜" => TripleSquare.legs 𝑺 (Tiles.mass w)
local notation "𝓩" => Gauge.zed (2*a) (1/a) w
local notation "𝓕" => Far (2*a) (1/a) w
local notation "𝜺" => endpointAt w d
local notation "𝑲" => Barb.kernel (2*a) (1/a) w d
local notation "𝓣" => Larch.trimer (L:=L) x a w t v β Z₀ d
local notation "𝓤" => Larch.change (L:=L) x a w t v β Z₀ d
local notation "𝕄" => TripleSquare.weight 𝑺 (Tiles.mass w)
local notation "𝕲" => TripleSquare.weight 𝑺 𝑫
local notation "𝑨" => Larch.gain L a w
set_option exponentiation.threshold 5000
omit [NeZero L] in
theorem half_eq (p : Site L) :
    Gauge.pick (2*a) (1/a) w (Gauge.half true) p = 𝓩 p^2/cost (momentum p) := by
  unfold Gauge.zed Gauge.pick Gauge.trim Gauge.half part Z
  split <;> simp

theorem tube (h : Frame x L a w) (hw : 2*w ≤ x^800) :
    (∑ q : Site L, 𝓩 q^2 * ∑ p, 𝓜 p q/𝓖 p q^2) ≤
      80 * Plume.share L (2*a) (1/a) w true * w * 𝑽^2 := by
  have hv := volume_pos L
  have hh := h.width
  have ht (q : Site L) : 𝓩 q^2 * (∑ p, 𝓜 p q/𝓖 p q^2) ≤
      80*𝑽 * Gauge.pick (2*a) (1/a) w (Gauge.half true) q := by
    rw [half_eq]
    by_cases hq : 𝓕 q
    · refine (mul_le_mul_of_nonneg_left ((radial w q).trans
        (mul_le_mul_of_nonneg_left (double_row h hw hq) (by positivity))) (sq_nonneg _)).trans_eq ?_
      ring
    rw [zed_zero hq];simp
  refine (sum_le_sum fun q _ => ht q).trans_eq ?_
  rw [←mul_sum,Plume.share,normAvg]
  field_simp

end Pollen
end Moat
