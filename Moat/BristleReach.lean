module

public import Moat.BristleAngle

/-! # Quadratic lower bound on the mass seen from a thin angle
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

omit [NeZero L] in
theorem axis_sq (h : Frame x L a w) : a^2 ≤ a := by nlinarith only [h.ap,h.small]

theorem reach_le (h : Frame x L a w) (hp : axis p < a) (hq : 𝓕 q)
    (hs : a*w ≤ s) (h₁ : height (𝑺-q-p) ≤ s) (h₂ : height p ≤ s) (h₃ : height q ≤ s) :
    a^2*reach w p ≤ 10^49*s := by
  have ha := h.ap
  have hw := h.width
  have hl := (mul_pos ha hw).trans_le hs
  have hr := ha.trans_le (h.selected hq).1
  have hu : 10^46*(s/axis q) ≤ 10^46*(s/a) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hl.le ha (h.selected hq).1) (by positivity)
  by_cases ht : 10^46*(s/axis q) < a
  · have hm := (window h hp hq hl h₁ h₂ h₃ ht).trans hu
    have hg := outgoing_gap q (p-𝑺)
    rw [show other q (p-𝑺) = 𝑺-q-p by unfold other;abel] at hg
    have hn := land_gap (p-𝑺)
    have hf : Atlas.step L ≤ w := h.fine.trans ((h.mono (i:=801)).trans h.low)
    have he : reach w p ≤ 3*w + 24*10^46*(s/a) := by
      unfold reach Loom.radius;linarith only [hm,hg,hn,hf]
    refine (mul_le_mul_of_nonneg_right (axis_sq h) (Loom.radius_pos hw _).le).trans
      ((mul_le_mul_of_nonneg_left he ha.le).trans ?_)
    rw [mul_add,show a*(24*10^46*(s/a)) = 24*10^46*s by field_simp]
    linarith only [hs,hl]
  have hh : a^2 ≤ 10^46*s := by
    have he := (not_lt.mp ht).trans hu
    rw [←mul_div_assoc,le_div_iff₀ ha] at he
    exact (sq a).trans_le he
  refine (mul_le_mul_of_nonneg_left (short h p) (sq_nonneg a)).trans ?_
  linarith only [hh,hl]

omit [NeZero L] in
theorem leg_bounds (w : ℝ) (p q : Site L) :
    let R := TripleSquare.legs 𝑺 (TripleSquare.dispersion (Tiles.mass w)) q p
    height (𝑺-q-p) ≤ √R ∧ height p ≤ √R ∧ height q ≤ √R := by
  dsimp
  unfold TripleSquare.legs
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.le_sqrt_of_sq_le ?_, Real.le_sqrt_of_sq_le ?_⟩
  · linarith only [kinetic w (𝑺-q-p),kinetic_pos w p,kinetic_pos w q]
  · linarith only [kinetic_pos w (𝑺-q-p),kinetic w p,kinetic_pos w q]
  linarith only [kinetic_pos w (𝑺-q-p),kinetic_pos w p,kinetic w q]

theorem lower_g (h : Frame x L a w) (hp : axis p < a) (hq : 𝓕 q) :
    a^4*reach w p^2 ≤ 10^98*𝓖 q p := by
  have he : a*w ≤ √(𝓖 q p) := by
    apply le_sqrt_of_sq_le
    rw [TripleSquare.legs]
    linarith only [h.edge (h.selected hq).1,
      show 𝑫 q = (Duet.band q)^2 + w^2*cost (momentum q) from rfl,
      sq_nonneg (Duet.band q),kinetic_pos w p,kinetic_pos w (𝑺-q-p)]
  obtain ⟨h₁,h₂,h₃⟩ := leg_bounds w p q
  have hh := pow_le_pow_left₀
    (mul_nonneg (sq_nonneg _) (Loom.radius_pos h.width (p-𝑺)).le)
    (reach_le h hp hq he h₁ h₂ h₃) 2
  rw [mul_pow,←pow_mul,mul_pow,sq_sqrt (legs_pos w q p),←pow_mul] at hh
  exact hh

end Bristle
end Moat
