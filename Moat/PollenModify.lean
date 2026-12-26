module

public import Moat.LarchAttain

/-! # Transferring trimer estimates through normalized repairs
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
theorem weight_le (hf : ∀ p, f p ≤ b * Loom.tariff w p) (T : Duet.Kernel L) :
    TripleSquare.weight 𝑺 f T ≤ b * TripleSquare.weight 𝑺 (Loom.tariff w) T := by
  simp only [TripleSquare.weight,mul_sum]
  refine sum_le_sum fun q _ => sum_le_sum fun p _ => ?_
  have hh : TripleSquare.legs 𝑺 f p q ≤ b * TripleSquare.legs 𝑺 (Loom.tariff w) p q := by
    simp only [TripleSquare.legs,mul_add]
    exact add_le_add (add_le_add (hf _) (hf _)) (hf _)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (sq_nonneg _)) (by positivity : 0 ≤ 𝑽^2/6)).trans_eq (by ring)

theorem modify (hw : 0 < w) (hn : phaseI/2 ≤ Plume.norm L (2*a) (1/a) w)
    (hp : Larch.penalty 𝑺 w 𝓤 ≤ t^2*w^3)
    (hf : ∀ p : Site L, 0 ≤ f p) (hb : 0 ≤ b) (hd : ∀ p, f p ≤ b * Loom.tariff w p)
    (hk : TripleSquare.weight 𝑺 f 𝑲 ≤ A * w^3) :
    TripleSquare.weight 𝑺 f 𝓣 ≤ 2*((2/phaseI)^2*A+b)*(t^2*w^3) := by
  have hc : TripleSquare.weight 𝑺 (Loom.tariff w) 𝓤 ≤ t^2*w^3 :=
    (le_add_of_nonneg_right (mul_nonneg hw.le (TripleSquare.first_ge _))).trans hp
  have hh := (weight_le hd 𝓤).trans (mul_le_mul_of_nonneg_left hc hb)
  rw [Larch.separate]
  refine (Barb.join 𝑺 f hf _ _).trans ?_
  rw [Larch.weight_scale,mul_pow]
  have ht := mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (Larch.gain_pos hn).le (Larch.gain_bound hn) 2) (sq_nonneg t)) hk
    (TripleSquare.positive 𝑺 hf 𝑲) (by positivity)
  exact (mul_le_mul_of_nonneg_left (add_le_add ht hh)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Pollen
end Moat
