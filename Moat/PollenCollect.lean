module

public import Moat.PollenNumerator

/-! # Weighted trimer bounds with a symmetric majorant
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
theorem weighted (hu : Duet.Full 𝑺 U) (hp : ∀ p q, 0 ≤ U p q)
    (he : ∀ p q, TripleSquare.legs 𝑺 f p q/𝓖 p q^2 ≤ U p q)
    (ha : (∑ q : Site L, 𝓩 q^2 * ∑ p, U p q) ≤ A * w * 𝑽^2)
    (hb : (∑ q : Site L, 𝜺 q^2 * ∑ p, U p q) ≤ b * w * 𝑽^2) :
    TripleSquare.weight 𝑺 f 𝑲 ≤ 3*(A+b)*w^3 := by
  have hv := volume_pos L
  let N := Barb.numerator (L:=L) (2*a) (1/a) w d
  have ht (p q : Site L) : TripleSquare.legs 𝑺 f p q * 𝑲 p q^2 ≤
      (w/𝑽^2)^2 * (N p q^2 * U p q) := by
    rw [Barb.kernel]
    exact le_trans (le_of_eq (show _ = (w/𝑽^2)^2 *
      (N p q^2 * (TripleSquare.legs 𝑺 f p q/𝓖 p q^2)) by unfold N;ring))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he p q)
        (sq_nonneg _)) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => sum_le_sum fun p _ => ht p q)
    (by positivity : 0 ≤ 𝑽^2/6)).trans ?_
  simp only [←mul_sum]
  have hh := (collect (a:=a) (w:=w) (d:=d) hu hp).trans
    (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by norm_num : (0:ℝ) ≤ 18))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (sq_nonneg (w/𝑽^2))) (by positivity : 0 ≤ 𝑽^2/6)).trans_eq ?_
  field_simp
  ring

end Pollen
end Moat
