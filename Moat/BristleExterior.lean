module

public import Moat.BristleThermal

/-! # The weighted expense of cancelling every exterior row
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bristle
open Contour Chords Fiber Ribbon Offset Tiles
open Shear hiding Arc
open LZ
variable {L : ℕ} [NeZero L] {i j p q k l : Site L}
    {x a w s t r δ b u m A β V : ℝ} {d : Momentum → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
local notation "𝑫" => TripleSquare.dispersion (Tiles.mass w)
local notation "𝓖" => TripleSquare.legs 𝑺 𝑫
local notation "𝓩" => Gauge.zed (2*a) (1/a) w
set_option exponentiation.threshold 5000

local notation "𝜺" => endpointAt w d
local notation "𝓡" => TripleSquare.resolvent 𝑺 𝑫
local notation "𝓔" => TripleSquare.exchange 𝑺 𝑫
local notation "𝓟" => Gauge.pick (2*a) (1/a) w Gauge.principal
local notation "𝓕" => Far (2*a) (1/a) w
variable {C : ℝ}
local notation "𝓢" => source (2*a) (1/a) w d
local notation "𝓤" => Barb.outside x (2*a) (1/a) w d
local notation "𝓗" => rest x a w t b d

def shelter (b C : ℝ) := 11520*b^2*C^4 + 10^215 + 640000*margin C^2
local notation "𝓣" => trace x a w t b d
local notation "𝓑" => sheet x a w t b d

theorem shelter_pos (b C : ℝ) : 0 < shelter b C := by unfold shelter;positivity

variable (h : Frame x L a w) (hd : Tame C d) (hc : C ≤ 1/x)
include h hd hc

theorem whole (p : Site L) :
    𝓣 p^2*reach w p ≤ 5*b^2 * 𝜺 p^2 + iceWeight x a w p + warm x a w C p := by
  have h₀ : 0 ≤ 5*b^2 * 𝜺 p^2 := by positivity
  have h₁ := ice_pos h p
  have h₂ := warm_pos x a w C p
  by_cases hn : closeToTip x w (p-𝑺)
  · exact (trace_near h hn).trans
      ((le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂))
  rcases lt_or_ge (axis p) a with hp|hp
  · exact (trace_cold h hd hc hp hn).trans
      ((le_add_of_nonneg_left h₀).trans (le_add_of_nonneg_right h₂))
  by_cases hb : band x a w p
  · rw [trace,ite_eq_left hb,zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact add_nonneg (add_nonneg h₀ h₁) h₂
  exact (warm_trace h hd hc hp hn hb).trans (le_add_of_nonneg_left (add_nonneg h₀ h₁))

theorem whole_sum :
    ∑ p : Site L, 𝓣 p^2*reach w p ≤ shelter b C * (x/a^8) * w * 𝑽 := by
  have hw := h.width
  have hx := h.pos
  have ha := h.ap
  have hv := volume_pos L
  refine (sum_le_sum (fun p _ => whole (t:=t) (b:=b) h hd hc p)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,←mul_sum]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (Plume.bound h.toScale hd)
    (by positivity : 0 ≤ 5*b^2)) (ice_sum h)) (warm_sum h C)).trans ?_
  have hu : a ≤ 1 := by linarith only [h.small]
  have h₁ : w ≤ x/a^8 :=
    (h.high.trans (by simpa using h.mono (i:=1) (j:=800) : x^800 ≤ x)).trans
      (le_div_self hx.le (pow_pos ha _) (pow_le_one₀ ha.le hu))
  have h₂ : x^7/a^8 ≤ x/a^8 :=
    div_le_div_of_nonneg_right (by simpa using h.mono (i:=1) (j:=7)) (by positivity)
  have h₃ : x/a^6 ≤ x/a^8 := div_le_div_of_nonneg_left hx.le (by positivity)
    (pow_le_pow_of_le_one ha.le hu (by decide))
  rw [shelter]
  linarith only [mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ b^2*C^4*w*𝑽),
    mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ w*𝑽),
    mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ margin C^2*w*𝑽)]

theorem exterior :
    Loom.norm w (sheet (L:=L) x a w t b d) ≤ shelter b C * (x/a^8) * w^3 := by
  have hv := volume_pos L
  have he : (∑ j : Site L, 𝓑 j^2*Loom.radius w j) =
      w^2*(∑ p : Site L, 𝓣 p^2 * reach w p) := by
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft 𝑺) _ _ fun j => ?_
    rw [sheet,mul_pow,show Equiv.addLeft 𝑺 j = 𝑺+j from rfl,reach,add_sub_cancel_left,mul_assoc]
  rw [Loom.norm,he,div_le_iff₀ hv]
  exact (mul_le_mul_of_nonneg_left (whole_sum (b:=b) (t:=t) h hd hc)
    (sq_nonneg w)).trans_eq (by ring)

end Bristle
end Moat
