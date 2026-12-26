module

public import Moat.MapleMoment
public import Moat.MapleShift

/-! # Difference bound for the low-frequency average under the angular window
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Maple
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral Moat.Pane Moat.Axial
variable {L : ℕ} [NeZero L] {x y z u i j k l p q : Site L}
    {r t s α A B C d a b : ℝ} {Z Y W : Finset (Site L)} {f g σ : Site L → ℝ}
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
local notation "𝑉" => volume L
local notation "𝑷" => Pane.kernel
local notation "𝒲" => Axial.window

theorem price (h : Frame r Z) (hw : Admissible s W) (hs : 0 < s) (x : Site L) :
    ∑ y, 𝒲 Z x y * delta (Screen.χ W s) x y ^ 2 ≤ 10^19*(s/r) := by
  let Y := thick L s
  have hy : Y ⊆ disk L (10*s) := Subset.rfl
  have hp := frac_pos hw.2.1
  have hr := h.1
  have hf : 0 ≤ frac Y := by unfold frac;have := volume_pos L;positivity
  have hq : frac Y ≤ 4000000 * frac W := hw.2.2.2
  have he : (frac W)^2*(∑ y, 𝒲 Z x y * delta (Screen.χ W s) x y ^ 2) ≤
      2*frac W*(∑ y, 𝒲 Z x y * diff Y x y) + 32*frac Y*(∑ y, 𝒲 Z x y * diff W x y) := by
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [mul_left_comm,mul_left_comm (2*frac W),mul_left_comm (32*frac Y),
      ←mul_add,←mul_pow]
    exact mul_le_mul_of_nonneg_left (project hw.2.1 Y x y) ((Axial.kernel h).pos x y)
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  refine he.trans ((add_le_add (mul_le_mul_of_nonneg_left (moment h hy x) (by positivity))
    (mul_le_mul_of_nonneg_left (moment h hw.2.2.1 x) (by positivity))).trans ?_)
  have hm := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ frac W*(s/r))
  have hn : 0 ≤ frac W^2*(s/r) := by positivity
  simp only [div_eq_mul_inv] at hm hn ⊢
  linarith only [hm,hn]

theorem swap (σ : Site L → ℝ) (x y : Site L) : delta σ x y = delta σ y x :=
  sum_congr rfl fun _ _ => norm_sub_rev ..

end Maple
end Moat
