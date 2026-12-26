module

public import Moat.LarchAttain

/-! # Pair norm and second differences at fixed mass
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Pollen
open Contour Chords Fiber Ribbon Offset Tiles Bristle
open Shear hiding Arc axis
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
local notation "𝓟" => Larch.pair (L:=L) a w t
local notation "𝑳" => Plume.norm L (2*a) (1/a) w
set_option exponentiation.threshold 5000
theorem pair_point (h : Frame x L a w) (hn : phaseI/2 ≤ 𝑳) (p : Site L) :
    0 ≤ 𝓟 p ∧ 𝓟 p ≤ (2/phaseI)*t^2/(w*𝑽)/a := by
  have ha := h.ap
  have hw := h.width
  have hv := volume_pos L
  have hi := phaseI_pos
  have hg := Larch.gain_pos hn
  rw [Larch.pair,Plume.pair]
  by_cases hp : 𝓕 p
  · have he : a ≤ cost (momentum p) := (h.selected hp).1.trans (J_le_cost (momentum p))
    rw [Gauge.pick_value hp,Gauge.principal]
    have hh : a ≤ radialIndex w p ^ 2 + cost (momentum p) :=
      he.trans (le_add_of_nonneg_left (sq_nonneg _))
    have hu := ha.trans_le hh
    rw [←mul_div_assoc,mul_one]
    exact ⟨by positivity,div_le_div₀ (by positivity) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Larch.gain_bound hn) (sq_nonneg _)) (by positivity))
      ha hh⟩
  rw [Gauge.pick,Gauge.trim,ite_eq_right hp,mul_zero]
  exact ⟨le_rfl,by positivity⟩

theorem pair_norm (h : Frame x L a w) (hn : phaseI/2 ≤ 𝑳) :
    Duet.first 𝓟 ≤ (2/phaseI)*t^4/(w*a) := by
  have ha := h.ap
  have hw := h.width
  have hv := volume_pos L
  have hi := (half_pos phaseI_pos).trans_le hn
  have hh (p : Site L) : 𝓟 p^2 ≤ (2/phaseI)*t^2/(w*𝑽)/a * 𝓟 p := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (pair_point h hn _).2 (pair_point h hn _).1
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => hh p) hv.le).trans_eq ?_
  rw [←mul_sum,Larch.normalized hi]
  field_simp

theorem pair_bend (h : Frame x L a w) (hn : phaseI/2 ≤ 𝑳) (ht : t^2 ≤ a^5) :
    Duet.first (Duet.push (Duet.push 𝓟)) ≤ (2/phaseI)*(t^2*w^3) := by
  have ha := h.ap
  have hw := h.width
  have hv := volume_pos L
  have hi := phaseI_pos
  have hh (p : Site L) : Duet.push (Duet.push 𝓟) p^2 ≤ ((1/a)*w)^4 * 𝓟 p^2 := by
    by_cases hp : 𝓕 p
    · have he : |Duet.band p| ≤ (1/a)*w := hp.2
      rw [Duet.push,Duet.push,mul_pow,mul_pow,←mul_assoc,←pow_add]
      simpa only [Even.pow_abs (show Even 4 from ⟨2,rfl⟩)] using
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) he 4) (sq_nonneg (𝓟 p))
    have hz : 𝓟 p = 0 := by
      rw [Larch.pair,Plume.pair,Gauge.pick,Gauge.trim,ite_eq_right hp,mul_zero]
    simp only [Duet.push,hz,mul_zero,zero_pow (by decide : 2 ≠ 0),le_refl]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => hh p) hv.le).trans ?_
  rw [←mul_sum,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (pair_norm h hn) (by positivity)).trans ?_
  refine le_trans (le_of_eq (show _ =
    (2/phaseI)*(t^2*w^3)*(t^2/a^5) by field_simp)) ?_
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr ht)

end Pollen
end Moat
