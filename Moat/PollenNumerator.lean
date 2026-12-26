module

public import Moat.LarchAttain

/-! # Symmetry and the sum of the six squared sources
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
theorem six {a b c d e f : ℝ} :
    (a+b+c+(d+e+f))^2 ≤ 6*((a^2+d^2)+(b^2+e^2)+(c^2+f^2)) := by
  have h (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    linarith only [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  linarith only [h a b c,h d e f,sq_nonneg (a+b+c-(d+e+f))]

omit [NeZero L] in
theorem gates (p q : Site L) (u : ℝ) :
    (u * Barb.gate (2*a) (1/a) w p q)^2 ≤ u^2 := by
  obtain ⟨hl,hu⟩ := Barb.gate_bounds (2*a) (1/a) w p q
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hl hu)

omit [NeZero L] in
theorem sources (p q : Site L) :
    Barb.numerator (2*a) (1/a) w d p q^2 ≤
      6*TripleSquare.legs 𝑺 (fun k => 𝓩 k^2 + 𝜺 k^2) p q := by
  unfold Barb.numerator TripleSquare.legs
  dsimp only
  exact six.trans (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (add_le_add le_rfl (gates ..)) (add_le_add le_rfl (gates ..)))
    (add_le_add le_rfl (gates ..))) (by norm_num))

theorem collect (h : Duet.Full 𝑺 U) (hu : ∀ p q, 0 ≤ U p q) :
    (∑ q, ∑ p, Barb.numerator (2*a) (1/a) w d p q^2 * U p q) ≤
      18*((∑ q, 𝓩 q^2 * ∑ p, U p q) + (∑ q, 𝜺 q^2 * ∑ p, U p q)) := by
  refine (sum_le_sum fun q _ => sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_right (sources (a:=a) (w:=w) (d:=d) p q) (hu p q)).trans_eq ?_
  simp only [mul_assoc,←mul_sum,TripleSquare.contract h,Duet.marginal,add_mul,sum_add_distrib]
  ring

end Pollen
end Moat
