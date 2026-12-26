module

public import Moat.BristleIdentity

/-! # The endpoint exchange has no singular angular weight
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

variable (h : Frame x L a w) (hd : Tame C d) (hc : C ≤ 1/x)
include h hd hc

theorem wing (p j : Site L) :
    |branch a w d p (𝑺+j)/𝓖 (𝑺+j) p| ≤
      high w C j * (16*C^3 * Track.weight w p / w^2) := by
  have hw := h.width
  have ht := hd.one
  have hr := Track.weight_pos w p
  have hh : 𝓖 (𝑺+j) p = w^2*Offset.energy w j p := by
    rw [←energy_eq hw,TripleSquare.legs,TripleSquare.legs,
      show 𝑺-(𝑺+j)-p = other p j by unfold other;abel,
      show 𝑺-p-other p j = 𝑺+j by unfold other;abel]
    ring
  rw [branch,endpointAt,add_sub_cancel_left,hh]
  by_cases hj : endpoint w d j = 0
  · rw [hj,zero_mul,zero_div,abs_zero]
    exact mul_nonneg (high_pos ..) (by positivity)
  obtain ⟨hl,hu⟩ := Barb.gate_bounds (2*a) (1/a) w p (𝑺-(𝑺+j)-p)
  have he := end_positive h.box h.toScale hd hc hj p
  rw [high_one h.toScale hd hj,one_mul,abs_div,abs_of_pos (mul_pos (sq_pos_of_pos hw) he),
    mul_comm (w^2),←div_div,abs_mul,abs_of_nonneg hl]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [←mul_one_div]
  exact (mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) hu).trans (hd.bound _))
    (radial_major hw ht (end_price h.box h.toScale hd hc hj p) (energy_lower w j p))
    (by positivity) (by linarith)).trans_eq (by ring)

theorem turned (p : Site L) :
    |turn a w d p| ≤ 36864*C^5 * Track.weight w p := by
  have hw := h.width
  have hv := volume_pos L
  have ht := hd.one
  have hr := Track.weight_pos w p
  rw [turn,TripleSquare.exchange,abs_div,abs_of_pos hv,div_le_iff₀ hv,
    ←Equiv.sum_comp (Equiv.addLeft 𝑺) (fun q => branch a w d p q / 𝓖 q p)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => wing h hd hc p j)).trans ?_)
  rw [←sum_mul]
  exact (mul_le_mul_of_nonneg_right (high_sum h.toScale ht)
    (by positivity : 0 ≤ 16*C^3*Track.weight w p/w^2)).trans_eq (by field_simp;ring)

theorem thin (hp : axis p < a) : turn a w d p = 0 := by
  have h₁ : ¬𝓕 p := by
    intro hh
    change jac false p < a at hp
    linarith only [hp,hh.1 false,h.ap]
  rw [turn,TripleSquare.exchange]
  suffices hs : ∀ q, branch a w d p q = 0 by simp [hs]
  intro q
  rw [branch]
  by_cases he : 𝜺 q = 0
  · rw [he,zero_mul]
  have h₂ : ¬𝓕 (𝑺-q-p) := by
    rw [show 𝑺-q-p = other p (q-𝑺) by unfold other;abel]
    intro hh
    have hl := end_near h.toScale (hd.mono hc) (j:=q-𝑺) he
    have hu := hl.trans (by simpa using h.mono (i:=1) (j:=799) : x^799 ≤ x)
    change jac false p < a at hp
    linarith only [hp,hh.1 false,h.ax,hu,(abs_le.mp (jac_move p (q-𝑺) false)).2]
  rw [Barb.gate,Barb.flag,Barb.flag,ite_eq_right h₁,ite_eq_right h₂]
  ring

end Bristle
end Moat
