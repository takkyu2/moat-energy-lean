module

public import Moat.OffsetPatch

/-! # Survival of the second low leg throughout the interior of the comparison chart
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Offset

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L] {K : Site L}
local notation "𝑽" => Moat.volume L
variable {α B ρ : ℝ} {f : Site L → ℝ}
set_option exponentiation.threshold 5000

open Chords
open Shear hiding Arc
open Drift hiding step radial
variable {u : ℝ × ℝ} {q k : Momentum} {a b c d r m : ℝ}

variable {G : Momentum → ℝ → ℝ} {H : ℝ × ℝ → ℝ} {o : Bool}

variable {j i P : Site L} {D v : Momentum} {U : Momentum × ℝ × ℝ}
variable {W : Site L → Site L → ℝ}

theorem choose_offset (h : Scale x L α B w) (hd : ‖D‖ ≤ B) :
    ∃ j : Site L, D ∈ plane w j ∧ closeToTip x w j := by
  have hx := h.pos
  have hw : w*‖D‖ ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hd h.width.le).trans (h.extent.trans (h.cap _))
  obtain ⟨j,hj⟩ := Offset.cover L h.width hw
  refine ⟨j,hj,?_⟩
  unfold closeToTip
  have hh : 2/x ≤ 1/x^7 := by
    field_simp
    simpa only [pow_zero] using h.drop (i:=0) (j:=6) (C:=2)
  have hu := norm_le_norm_sub_add (location w j) D
  linarith only [hu,close h hj,hd,h.bound,h.cap 36,h.outer,hh,show 2/x=2*(1/x) by ring]

theorem inner_both (h : Scale x L α B w) (e : Arc) (hz : u.1 ∈ Set.Ioo (0:ℝ) 1)
    (ht : inner α B (D,u)) : ∃ j P, Both x L α B w e u D P j := by
  have hp : Scale x L (2*α) B w :=
    { h with inner := by linarith only [h.alpha,h.inner] }
  have hd : ‖D‖ ≤ B := by linarith only [ht.2,h.range,abs_nonneg u.2]
  obtain ⟨j,hj,hj'⟩ := choose_offset h hd
  have hu : Ribbon.inside (2*α) B u :=
    ⟨by linarith only [ht.1],by linarith only [ht.2,norm_nonneg D]⟩
  obtain ⟨P,hP⟩ := core_hit hp e hz hu
  have hh : Far α B w P :=
    ⟨fun o => le_trans (by linarith only [h.alpha]) (hP.support.1 o),hP.support.2⟩
  have hk : Patch x L α B w e u D P j :=
    ⟨⟨h,hz,hP.valid,hP.cell,hh⟩,hj,hj'⟩
  refine ⟨j,P,hk,?_,?_⟩
  · intro o
    have hh' : x^793 ≤ x := by simpa using h.mono (i:=1) (j:=793)
    linarith only [(abs_le.mp (jac_move P j o)).1,near h hj',hh',hP.support.1 o,h.inner,h.pos]
  · change |Duet.band (other P j)| ≤ B*w
    rw [radial_eq_band h.width,abs_mul,abs_of_pos h.width,mul_comm]
    apply mul_le_mul_of_nonneg_right _ h.width.le
    have hv : |moved D (arc e u.1) u.2| ≤ B/2 :=
      (abs_add_le ..).trans ((add_le_add le_rfl (shift_bound _ _)).trans ht.2)
    linarith only [hv,abs_sub_abs_le_abs_sub (radialIndex w (other P j))
      (moved D (arc e u.1) u.2),hk.partner,h.cap 34,h.outer]

end Offset
end Moat
