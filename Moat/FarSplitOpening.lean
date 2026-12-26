module

public import Moat.FarSplitGap

/-! # Angular and radial separation for both scattering directions
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace FarSplit
open FourLeg Chords SplitLeg
variable {L : ℕ} [NeZero L] {Q P k l p q u v : Site L} {e : Bool}
    {t a b Y w h H D K C ε r ρ β Z : ℝ} {T U : Duet.Kernel L} {A B : Array4 L ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
variable (m : Scatter.Range L r K (a/2) C ε H h D)
include m
omit [NeZero L] in
theorem margin : H < h/2 := by
  have hu := mul_le_mul_of_nonneg_right m.cut m.tol.le
  have he : ε ≤ 1/3 := by linarith only [hu,m.trim]
  linarith only [m.hpos,m.low,mul_le_mul_of_nonneg_right he m.hpos.le]

theorem separate (hv : regular a H v) (he : prob e C H h D v k ≠ 0) :
    h ≤ step e k ∧ step e k ≤ D ∧ gap (k-pole L e) 0 ≤ 8*C*step e k ∧
    H < height k ∧ Bristle.axis k ≤ a/4 ∧
    H < height (pole L e+v-k) ∧ a/4 < Bristle.axis (pole L e+v-k) := by
  have ht : Scatter.prob C H h D (incoming e v) (turn e k) ≠ 0 := he
  obtain ⟨hi,hd,hj,hx⟩ := Scatter.allowed_of_ne ht
  have hs := (m.head_size hd hj).1
  have hu := m.distinct (low m.even e hv) ht
  have hg := ball m ht
  rw [gap_turn] at hg
  rw [Scatter.at_head] at hs
  unfold Scatter.other at hx
  rw [Scatter.at_head,partner] at hx
  have h₁ : H < height (turn e k) :=
    (margin m).trans_le ((div_le_div_of_nonneg_right hi (by norm_num : (0:ℝ) ≤ 2)).trans hs)
  have h₂ : H < height (turn e (pole L e+v-k)) := hx
  rw [height_turn] at h₁ h₂
  have h₃ := hu.2.2.1
  have h₄ := lt_of_not_ge hu.2.2.2.2
  rw [jac m.even,axis_turn] at h₃
  rw [partner,jac m.even,axis_turn] at h₄
  exact ⟨hi,hd,hg,h₁,by linarith only [h₃],h₂,by linarith only [h₄]⟩

theorem head_kin (he : prob e C H h D v k ≠ 0) : step e k ^ 2 ≤ 4*kin k := by
  have ht : Scatter.prob C H h D (incoming e v) (turn e k) ≠ 0 := he
  obtain ⟨_,hd,hj,_⟩ := Scatter.allowed_of_ne ht
  have hs := (m.head_size hd hj).1
  rw [Scatter.at_head] at hs
  have hx : step e k/2 ≤ height (turn e k) := hs
  rw [height_turn] at hx
  have hm := pow_le_pow_left₀ (show 0 ≤ step e k/2 by unfold step;positivity) hx 2
  rw [height,sq_abs,div_pow] at hm
  change _ ≤ 4 * Moat.g (momentum k)^2
  linarith only [hm]

end FarSplit
end Moat
