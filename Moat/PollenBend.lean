module

public import Moat.PollenCollect
public import Moat.PollenFourth
public import Moat.PollenModify

/-! # Uniform fourth band moment after trimer repair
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
def bending := 2*((2/phaseI)^2*(3*(2048000+1))+9)

theorem fourth_kernel (h : Frame x L a w) (hd : Tame C d) (hc : 2304*C^4*w ≤ 1) :
    TripleSquare.weight 𝑺 fourth 𝑲 ≤ 3*(2048000+1)*w^3 := by
  refine weighted (U:=fun _ _ => 1) ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    (fun _ _ => zero_le_one) (fourth_le (w:=w)) (constant_row (source_sum h))
    (constant_row ((Plume.bound h.toScale hd).trans ?_))
  have hv := volume_pos L
  rw [sq,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc h.width.le) hv.le

omit [NeZero L] in
theorem tariff (p : Site L) : fourth p ≤ 9*Loom.tariff w p := by
  have he : Duet.band p^2 ≤ Loom.tariff w p := (le_add_of_nonneg_right
    (Plume.positive w p)).trans (le_add_of_nonneg_right (sq_nonneg _))
  rw [fourth,show 4 = 2+2 by decide,pow_add]
  exact mul_le_mul (g_sq_le_nine (momentum p)) he (sq_nonneg _) (by norm_num)

theorem bend (h : Frame x L a w)
    (hd : Tame C d) (hc : 2304*C^4*w ≤ 1)
    (hn : phaseI/2 ≤ Plume.norm L (2*a) (1/a) w)
    (hp : Larch.penalty 𝑺 w 𝓤 ≤ t^2*w^3) :
    Duet.second (Duet.lift 𝑺 (Duet.lift 𝑺 𝓣))/2 ≤ bending * (t^2*w^3) := by
  have hh := modify h.width hn hp (fun p => show 0 ≤ fourth p from by unfold fourth;positivity)
    (by norm_num : (0:ℝ) ≤ 9) tariff (fourth_kernel h hd hc)
  rw [TripleSquare.weight_eq (Larch.trimer_sym ..)] at hh
  refine le_trans (le_of_eq ?_) hh
  simp only [Duet.second,Duet.lift,fourth,mul_pow,div_eq_mul_inv,←mul_assoc,
    ←pow_add]
  ring

end Pollen
end Moat
