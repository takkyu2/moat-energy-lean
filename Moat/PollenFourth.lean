module

public import Moat.PollenRadial

/-! # Uniform squared source bounds and fourth powers of the band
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
def fourth (p : Site L) := Duet.band p^4

omit [NeZero L] in
theorem fourth_le (p q : Site L) : TripleSquare.legs 𝑺 fourth p q / 𝓖 p q^2 ≤ 1 := by
  have ht (k : Site L) : fourth k ≤ 𝑫 k^2 := by
    rw [fourth,show 4 = 2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_right (Plume.positive ..)) 2
  have hp (k : Site L) : 0 ≤ 𝑫 k := add_nonneg (sq_nonneg _) (Plume.positive ..)
  have hh : TripleSquare.legs 𝑺 fourth p q ≤ 𝓖 p q^2 := by
    refine (add_le_add (add_le_add (ht p) (ht q)) (ht (𝑺-p-q))).trans ?_
    rw [TripleSquare.legs]
    linarith only [mul_nonneg (hp p) (hp q),mul_nonneg (hp p) (hp (𝑺-p-q)),
      mul_nonneg (hp q) (hp (𝑺-p-q))]
  exact div_le_one_of_le₀ hh (sq_nonneg _)

theorem source_sum (h : Frame x L a w) :
    (∑ q : Site L, 𝓩 q^2) ≤ 2048000*w*𝑽 := by
  have hz (q : Site L) : 𝓩 q^2 ≤ 64*Track.weight w q := by
    rw [←sq_abs,sq]
    exact (mul_le_of_le_one_right (abs_nonneg _) (zed_bound
      (by linarith only [h.ap] : 0 < 2*a) _ _ _)).trans (zed_radial h.ap h.width _)
  refine (sum_le_sum fun q _ => hz q).trans ?_
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (all_weight h.width (enough h.toScale))
    (by norm_num : (0:ℝ) ≤ 64)).trans_eq (by ring)

theorem constant_row (hf : ∑ p, f p^2 ≤ A*w*𝑽) :
    (∑ q, f q^2 * ∑ _p : Site L, (1:ℝ)) ≤ A*w*𝑽^2 := by
  have hv := volume_pos L
  rw [←sum_mul,show ∑ _p : Site L, (1:ℝ) = 𝑽 by simp [Moat.volume,sq]]
  exact (mul_le_mul_of_nonneg_right hf hv.le).trans_eq (by ring)

end Pollen
end Moat
