module

public import Moat.PollenRadial

/-! # The endpoint contribution to the trimer mass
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
theorem compare_inv {m e : ℝ} (hm : 0 ≤ m) (he : m ≤ e) :
    m/e^2 ≤ 1/e := by
  by_cases hz : e = 0
  · simp [hz]
  have hp := lt_of_le_of_ne (hm.trans he) (Ne.symm hz)
  field_simp
  exact he

theorem row_end (h : Frame x L a w) (hd : Tame C d) (hc : C ≤ 1/x)
    (hq : 𝜺 q ≠ 0) :
    (∑ p, 𝓜 p q/𝓖 p q^2) ≤ 512000*C^2 * 𝑽 / w := by
  have hw := h.width
  let j := q-𝑺
  have hp (p : Site L) : 𝓜 p q/𝓖 p q^2 ≤ 16*C^2 / w^2 * Track.weight w p := by
    refine (compare_inv (mass_bound w p q).1 (mass_bound w p q).2).trans ?_
    have he : 𝓖 p q = w^2 * Offset.energy w j p := by
      rw [←energy_eq hw,TripleSquare.legs,TripleSquare.legs,
        show 𝑺-p-q = other p j by unfold other j;abel,
        show 𝑺-p-other p j = q by unfold other j;abel]
      ring
    have hh := radial_major hw hd.one (end_price h.box h.toScale hd hc
      (show endpoint w d j ≠ 0 from hq) p) (energy_lower w j p)
    rw [he,mul_comm (w^2),←div_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hh (sq_nonneg _)
  refine (sum_le_sum fun p _ => hp p).trans ?_
  rw [←mul_sum]
  refine (mul_le_mul_of_nonneg_left (all_weight hw (enough h.toScale))
    (by positivity : 0 ≤ 16*C^2/w^2)).trans_eq ?_
  field_simp
  ring

theorem edge (h : Frame x L a w) (hd : Tame C d) (hc : C ≤ 1/x) :
    (∑ q : Site L, 𝜺 q^2 * ∑ p, 𝓜 p q/𝓖 p q^2) ≤
      (512000*2304)*C^6 * w * 𝑽^2 := by
  have hv := volume_pos L
  have hw := h.width
  refine (sum_le_sum (g:=fun q : Site L => 𝜺 q^2 * (512000*C^2 * 𝑽 / w)) ?_).trans ?_
  · intro q _
    by_cases hq : 𝜺 q = 0
    · simp [hq]
    exact mul_le_mul_of_nonneg_left (row_end h hd hc hq) (sq_nonneg _)
  rw [←sum_mul]
  refine (mul_le_mul_of_nonneg_right (Plume.bound h.toScale hd) (by positivity)).trans_eq ?_
  field_simp

end Pollen
end Moat
