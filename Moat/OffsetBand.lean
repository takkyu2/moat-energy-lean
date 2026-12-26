module

public import Moat.OffsetPatch

/-! # Squared radial errors after the reflection and the carrier shift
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

theorem sq_error (hx : Small x) (ha : |a| ≤ 1/x) (hd : |a-b| ≤ x^34) :
    |a^2-b^2| ≤ x^32 := by
  have hp := hx.pos
  have hh : 1 ≤ 1/x := (one_le_div hp).mpr hx.one
  have he : |a+b| ≤ 3/x :=
    (abs_add_le ..).trans (by
      linarith only [ha,hd,hx.cap 34,hh,abs_sub_abs_le_abs_sub b a,
        abs_sub_comm a b,show 3/x=3*(1/x) by ring])
  rw [sq_sub_sq,abs_mul]
  refine (mul_le_mul he hd (abs_nonneg _) (by positivity)).trans ?_
  rw [show 3/x*x^34 = 3*x^33 by field_simp]
  exact hx.drop

variable (h : Both x L α B w e u D P j)
include h

theorem Both.tip_sq (hL : 4 ∣ L) :
    |radialIndex w (Duet.tip L+j)^2 - D.1^2| ≤ x^27 := by
  have hx := h.pos
  have ht := h.tip hL
  have hd : |-D.1| ≤ 2/x^7 := (abs_neg _).trans_le
    ((dx_le D).trans (Offset.range h.toScale h.localize h.offset))
  have hh := (one_le_div (pow_pos hx 7)).mpr (h.cap _)
  have he : |radialIndex w (Duet.tip L+j) + -D.1| ≤ 5/x^7 :=
    (abs_add_le ..).trans (by
      linarith only [hd,ht,h.cap 35,hh,
        abs_sub_abs_le_abs_sub (radialIndex w (Duet.tip L+j)) (-D.1),
        show 5/x^7=5*(1/x^7) by ring,show 2/x^7=2*(1/x^7) by ring])
  rw [←neg_sq D.1,sq_sub_sq,abs_mul]
  refine (mul_le_mul he ht (abs_nonneg _) (by positivity)).trans ?_
  rw [show 5/x^7 * x^35 = 5*x^28 by field_simp]
  exact h.drop

theorem Both.partner_sq :
    |radialIndex w (other P j)^2 - moved D (arc e u.1) u.2 ^2| ≤ x^32 :=
  sq_error h.toSmall ((radial_mem h.width h.retained).trans h.bound) h.partner

theorem Both.other_cost_lower : x ≤ cost (momentum (other P j)) := by
  refine le_trans ?_ (J_le_cost _)
  change x ≤ jac false (other P j)
  linarith only [h.inner,h.pos,h.retained.1 false]

theorem Both.partner_response :
    |Z (momentum (other P j)) (radialIndex w (other P j)) -
      Z (arc e u.1) (moved D (arc e u.1) u.2)| ≤ x^28 := by
  have hx := h.pos
  have hc := h.other_cost_lower
  have hd := h.lower.trans (J_le_cost _)
  have hm := cost_le (momentum (other P j))
  have hh : |cost (momentum (other P j))| ≤ 16 := by rw [abs_of_pos (hx.trans_le hc)];exact hm
  have hu : |radialIndex w (other P j)^2 + cost (momentum (other P j)) -
      (moved D (arc e u.1) u.2 ^2 + cost (arc e u.1))| ≤ x^31 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h.partner_sq,abs_le.mp h.partner_cost,
      h.mono (i:=32) (j:=318),h.drop (i:=31) (j:=32) (C:=2)]
  rw [Z,Z,radial,radial]
  refine (Gauge.fraction hx (hc.trans (le_add_of_nonneg_left (sq_nonneg _)))
    (hd.trans (le_add_of_nonneg_left (sq_nonneg _))) _ _).trans ?_
  refine (add_le_add (div_le_div_of_nonneg_right h.partner_cost hx.le)
    (div_le_div_of_nonneg_right (mul_le_mul hh hu (abs_nonneg _) (by norm_num)) (sq_nonneg _))).trans ?_
  rw [show x^318/x = x^317 by field_simp,show 16*x^31/x^2 = 16*x^29 by field_simp]
  linarith only [h.mono (i:=29) (j:=317),h.drop (i:=28) (j:=29) (C:=17)]

end Offset
end Moat
