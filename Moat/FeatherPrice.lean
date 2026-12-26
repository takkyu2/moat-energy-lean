module

public import Moat.FeatherRange

/-! # Relative control of the complete row at a retained momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Feather

open MeasureTheory Contour
local notation "𝕍" => MeasureTheory.volume
open LZ


variable {s : Bool} {x y w z t : ℝ} {e : Arc}
variable {F : Momentum → ℝ}

open Fiber Tiles Atlas Ribbon
variable {L : ℕ} [NeZero L]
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

variable {d : Momentum → ℝ}

variable {l k p : Site L} {C t₀ δ τ : ℝ}
local notation "𝑺" => Duet.tip L

open Offset

def coeff (w : ℝ) (d : Momentum → ℝ) (j P : Site L) := 2*Offset.value w P + endpoint w d j

variable (h : Patch x L α B w e u D P j)
include h

theorem tip_sq (hL : 4 ∣ L) :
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


theorem difference (hL : 4 ∣ L) :
    |Offset.energy w j P - a₁ D (arc e u.1) u.2| ≤ x^25 := by
  have hh := Gauge.cell_pair h.toHit
  have hc : 0 ≤ cost (momentum (Duet.tip L+j)) := by unfold cost J; positivity
  rw [Offset.energy,Offset.price,Offset.price,Offset.price,a₁,a₀,abs_le]
  constructor <;> linarith only [abs_le.mp hh.den_diff,abs_le.mp (tip_sq h hL),
    h.tip_cost hL,hc,abs_le.mp h.partner_cost,abs_le.mp (partner_sq h),
    h.mono (i:=26) (j:=27),h.mono (i:=26) (j:=33),h.mono (i:=26) (j:=792),
    h.mono (i:=26) (j:=318),h.drop (i:=25) (j:=26) (C:=5)]

theorem price_bound (hd : Tame (1/x) d) :
    |coeff w d j P| ≤ 1/x^2 := by
  have hx := h.pos
  have hc := response_bound (hx.trans_le (Gauge.cell_pair h.toHit).left) (radialIndex w P)
  have hh := (one_le_div hx).mpr h.one
  refine le_trans (b:=3/x) ?_ ?_
  · refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    unfold Offset.value endpoint
    linarith only [hc,hh,hd.bound (location w j),show 3/x=3*(1/x) by ring]
  field_simp
  simpa using h.drop (i:=0) (j:=1) (C:=3)

theorem price_change (hd : Tame (1/x) d) :
    |coeff w d j P - (2*Z (arc e u.1) u.2 + d D)| ≤ x^24 := by
  have hx := h.pos
  have he : |endpoint w d j - d D| ≤ x^35 := by
    refine (hd.change _ _).trans
      ((mul_le_mul_of_nonneg_left (close h.toScale h.offset) (by positivity : 0 ≤ 1/x)).trans ?_)
    exact le_of_eq (by field_simp)
  have hh : |Offset.value w P - Z (arc e u.1) u.2| ≤ x^25 :=
    (Gauge.cell_pair h.toHit).rad.trans h.mono
  rw [coeff,abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp hh,h.mono (i:=25) (j:=35),
    h.drop (i:=24) (j:=25) (C:=3)]

theorem fraction (hL : 4 ∣ L) (hd : Tame (1/x) d) :
    |coeff w d j P/Offset.energy w j P -
      (2*Z (arc e u.1) u.2 + d D)/a₁ D (arc e u.1) u.2| ≤ x^20 := by
  have hx := h.pos
  refine (Gauge.fraction hx (lower_grid h) (lower_limit h) _ _).trans ?_
  refine (add_le_add (div_le_div_of_nonneg_right (price_change h hd) hx.le)
    (div_le_div_of_nonneg_right (mul_le_mul (price_bound h hd) (difference h hL)
      (abs_nonneg _) (by positivity)) (sq_nonneg _))).trans ?_
  rw [show x^24/x=x^23 by field_simp,show 1/x^2*x^25/x^2=x^21 by field_simp]
  linarith only [h.mono (i:=21) (j:=23),h.drop (i:=20) (j:=21) (C:=2)]

end Feather
end Moat
