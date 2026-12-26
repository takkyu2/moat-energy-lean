module

public import Moat.FiberSum
public import Moat.TilesAsymptotic

/-! # A mesh fine enough for the scaled radial coordinate and the moving finite part
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ribbon

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords Shear
open Drift hiding step
variable {u : ℝ × ℝ} {q k : Momentum} {a b r : ℝ}

structure Scale (x : ℝ) (L : ℕ) (α B w : ℝ) : Prop extends Small x where
  inner : 4*x ≤ α
  outer : 2 ≤ B
  bound : B ≤ 1/x
  low : x^801 ≤ w
  high : w ≤ x^800
  fine : Atlas.step L ≤ x^840

omit [NeZero L] in
theorem Scale.alpha (h : Scale x L α B w) : 0 < α :=
  lt_of_lt_of_le (by linarith only [h.pos]) h.inner

omit [NeZero L] in
theorem Scale.width (h : Scale x L α B w) : 0 < w := (pow_pos h.pos _).trans_le h.low

omit [NeZero L] in
theorem Scale.range (h : Scale x L α B w) : 0 < B := by linarith only [h.outer]

omit [NeZero L] in
theorem Scale.extent (h : Scale x L α B w) : B*w ≤ x^799 := by
  have hx := h.pos
  refine (mul_le_mul h.bound h.high h.width.le (by positivity)).trans_eq ?_
  field_simp

omit [NeZero L] in
theorem Scale.narrow (h : Scale x L α B w) : 4 * Atlas.step L ≤ x^36 * w := by
  refine (mul_le_mul_of_nonneg_left h.fine (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.low (pow_nonneg h.pos.le 36))
  rw [←pow_add]; exact h.drop

omit [NeZero L] in
theorem Scale.mesh (h : Scale x L α B w) : Mesh L α B w (x^36) := by
  have hx := h.pos
  have h₁ : B*w + 2*Atlas.step L ≤ 3*x^799 := by
    linarith only [h.extent,h.fine,h.mono (i:=799) (j:=840)]
  have ha : x ≤ α := by linarith only [hx,h.inner]
  refine ⟨h.alpha,h.width,h.range,?_,?_,h.narrow,?_⟩
  · exact le_trans (by linarith only [h₁,h.drop (i:=2) (j:=799) (C:=24)] : _ ≤ x^2)
      (pow_le_pow_left₀ hx.le ha 2)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (pow_nonneg hx.le 36))
    rw [←pow_succ,show (36:ℕ)+1=37 by decide]
    linarith only [h₁,h.drop (i:=37) (j:=799) (C:=6)]
  · exact (mul_le_mul_of_nonneg_left h.fine (by norm_num : (0:ℝ) ≤ 2)).trans (h.drop (i:=36))

omit [NeZero L] in
theorem Scale.thin (h : Scale x L α B w) : w^2 ≤ x^1590 := by
  refine (pow_le_pow_left₀ h.width.le h.high 2).trans ?_
  rw [←pow_mul]; exact h.mono

def radialIndex (w : ℝ) (K : Site L) := Duet.band K / w

omit [NeZero L] in
theorem radial_eq_band (hw : 0 < w) (K : Site L) : Duet.band K = w*radialIndex w K :=
  (mul_div_cancel₀ _ hw.ne').symm

omit [NeZero L] in
theorem radial_mem (hw : 0 < w) (hk : Far α B w K) : |radialIndex w K| ≤ B := by
  rw [radialIndex,abs_div,abs_of_pos hw,div_le_iff₀ hw]
  exact hk.2

theorem index_estimate (h : Scale x L α B w) (hk : k ∈ Tiles.tile K) (ht : g k = w*t) :
    |radialIndex w K - t| ≤ x^36 := by
  have hw := h.width
  apply le_of_mul_le_mul_right _ hw
  rw [←abs_of_pos hw,←abs_mul,abs_of_pos hw,sub_mul,mul_comm _ w,
    ←radial_eq_band hw,mul_comm t w,←ht,abs_sub_comm]
  exact (band_error hk.1 hk.2).trans h.narrow

end Ribbon
end Moat
