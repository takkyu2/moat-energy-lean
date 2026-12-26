module

public import Moat.RibbonHit

/-! # Every cell in the smaller core survives, and only retained cells contribute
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

def inside (α B : ℝ) (u : ℝ × ℝ) := 4*α ≤ u.1^2 ∧ |u.2| ≤ B/2

theorem core_live (h : Scale x L α B w) (e : Arc) (hz : u.1 ∈ Set.Ioo (0:ℝ) 1)
    (hc : inside α B u) : u ∈ live e w := by
  have hx := h.pos
  have h₁ : |w*u.2| ≤ x^799 := by
    rw [abs_mul,abs_of_pos h.width,mul_comm]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hc.2,h.range] : |u.2| ≤ B)
      h.width.le).trans h.extent
  have h₂ : x^799 < u.1^4/2 := by
    have hh : x ≤ u.1^2 := by linarith only [hx,h.inner,hc.1]
    have ht := pow_le_pow_left₀ hx.le hh 2
    rw [←pow_mul,show (2:ℕ)*2=4 by decide] at ht
    linarith only [ht,h.drop (i:=2) (j:=799) (C:=4),pow_pos hx 799]
  obtain ⟨ha,hb⟩ := cos_margin e hz
  have hl := (coord_inside hz).2
  unfold coord at hl
  change 1-cos (arc e u.1).1 + w*u.2 ∈ Set.Ioo (-1:ℝ) 1
  constructor <;> linarith only [ha,hb,hl,abs_le.mp h₁,h₂]

theorem core_hit (h : Scale x L α B w) (e : Arc) (hz : u.1 ∈ Set.Ioo (0:ℝ) 1)
    (hc : inside α B u) : ∃ K, Hit x L α B w e u K := by
  have hv := core_live h e hz hc
  obtain ⟨K,hk⟩ := point_tiles L hz hv
  refine ⟨K,h,hz,hv,hk,?_,?_⟩
  · have ht : |w*u.2| ≤ x^798 := by
      rw [abs_mul,abs_of_pos h.width,mul_comm]
      exact (mul_le_mul_of_nonneg_right (by linarith only [hc.2,h.range] : |u.2| ≤ B)
        h.width.le).trans (h.extent.trans h.mono)
    have hd : |J (point e w u) - J (arc e u.1)| ≤ x^396 :=
      (abs_abs_sub_abs_le _ _).trans ((abs_sin_sub_sin_le _ _).trans
        ((dy_le (point e w u - arc e u.1)).trans (point_near h.toSmall hz hv ht)))
    have hh : 2*Atlas.step L ≤ x := by
      have hm := (mul_le_mul_of_nonneg_left h.fine (by norm_num : (0:ℝ) ≤ 2)).trans
        (h.drop (i:=1))
      simpa using hm
    have hi : x^396 ≤ x := by simpa using h.mono (i:=1) (j:=396)
    rintro (_|_)
    · change α ≤ |Chords.s K.2|
      have hj : |(J (point e w u) - |Chords.s K.2|)| ≤ 2*Atlas.step L := (cell_error hk.2).2
      linarith only [hh,hi,h.pos,h.inner,hc.1,(angles e hz).2,(abs_le.mp hd).1,(abs_le.mp hj).2]
    · change α ≤ |Chords.s K.1|
      have hj : |(|sin (arc e u.1).1|-|Chords.s K.1|)| ≤ 2*Atlas.step L := (cell_error hk.1).2
      linarith only [hh,h.pos,h.inner,hc.1,(angles e hz).1,(abs_le.mp hj).2]
  · change |Duet.band K| ≤ B*w
    rw [radial_eq_band h.width,abs_mul,abs_of_pos h.width,mul_comm]
    apply mul_le_mul_of_nonneg_right _ h.width.le
    have hi := index_estimate h hk (point_level h.width hv)
    linarith only [hc.2,h.cap 36,h.outer,hi,abs_sub_abs_le_abs_sub (radialIndex w K) u.2]

theorem grid_hit (h : Scale x L α B w) (hz : u.1 ∈ Set.Ioo (0:ℝ) 1)
    (hf : ∀ K, f K ≠ 0 → Far α B w K) (hn : grid e w f u ≠ 0) :
    ∃ K, Hit x L α B w e u K := by
  rw [grid,sample_eq] at hn
  split at hn
  · rename_i hv
    obtain ⟨K,hk,hf'⟩ := selected (right_ne_zero_of_mul hn)
    exact ⟨K,h,hz,hv,hk,hf _ hf'⟩
  exact False.elim (hn rfl)

end Ribbon
end Moat
