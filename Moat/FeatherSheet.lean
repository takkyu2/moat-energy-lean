module

public import Moat.FeatherPrice
public import Moat.FeatherReflect

/-! # A summable majorant for the sheet at an arbitrary offset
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

def entry (x α B w : ℝ) (d : Momentum → ℝ) (j P : Site L) :=
  if Far α B w P ∧ closeToTip x w j then coeff w d j P / Offset.energy w j P else 0

def chart (d : Momentum → ℝ) (e : Arc) (D : Momentum) (u : ℝ × ℝ) :=
  onChart (leaf D) e u + d D * chartK e D u

def major (d : Momentum → ℝ) (e : Arc) (D : Momentum) (u : ℝ × ℝ) :=
  2*chart (fun v => |d v|) e D u

omit [NeZero L] in
theorem active (hn : entry x α B w d j P ≠ 0) : Far α B w P ∧ closeToTip x w j :=
  by_contra fun h => hn (ite_eq_right h)

theorem chart_test (d : Momentum → ℝ) (e : Arc) (D : Momentum) :
    Integrable (chart d e D) chartMeasure :=
  (leaf_chart D e).1.add ((chartK_test e D).1.const_mul _)

theorem integrated (d : Momentum → ℝ) (D : Momentum) :
    ∑ e, ∫ u, chart d e D u ∂chartMeasure = N D + d D * K D := by
  have he (e : Arc) : (∫ u, chart d e D u ∂chartMeasure) =
      (∫ u, chartN e D u ∂chartMeasure) + d D * ∫ u, chartK e D u ∂chartMeasure := by
    unfold chart
    rw [integral_add (leaf_chart D e).1 ((chartK_test e D).1.const_mul _),
      integral_const_mul,(leaf_chart D e).2]
  simp_rw [he]
  rw [sum_add_distrib,←mul_sum,K_as_sum,N_as_sum]

theorem ratio_change (hL : 4 ∣ L) (h : Patch x L α B w e u D P j)
    (hd : Tame (1/x) d) :
    |J (arc e u.1)/J (point e w u)*(coeff w d j P/Offset.energy w j P) -
      (2*Z (arc e u.1) u.2+d D)/a₁ D (arc e u.1) u.2| ≤ x^19 := by
  have hx := h.pos
  let R := J (arc e u.1)/J (point e w u)
  let z := coeff w d j P/Offset.energy w j P
  have hz : |z| ≤ 1/x^3 := by
    unfold z
    rw [abs_div,abs_of_pos (hx.trans_le (lower_grid h))]
    exact (div_le_div₀ (by positivity) (price_bound h hd) hx (lower_grid h)).trans_eq
      (by field_simp)
  have hh : |(R-1)*z| ≤ x^20 := by
    rw [abs_mul]
    refine (mul_le_mul h.ratio hz (abs_nonneg _) (by positivity)).trans ?_
    rw [show x^390*(1/x^3)=x^387 by field_simp]
    exact h.mono
  change |R*z - _| ≤ _
  rw [show R*z = (R-1)*z+z by ring,add_sub_assoc]
  exact (abs_add_le ..).trans ((add_le_add hh (fraction h hL hd)).trans
    (by rw [←two_mul];exact h.drop))

theorem precision (hL : 4 ∣ L) (h : Patch x L α B w e u D P j)
    (hd : Tame (1/x) d) :
    |sheet e w (entry (L:=L) x α B w d) (D,u) - chart d e D u| ≤
      Contour.density u.1*x^19 := by
  have he : chart d e D u = Contour.density u.1 *
      ((2*Z (arc e u.1) u.2 + d D)/a₁ D (arc e u.1) u.2) := by
    unfold chart chartK onChart leaf pointK
    ring
  rw [sheet_value h.offset,h.value,entry,ite_eq_left ⟨h.support,h.localize⟩,
    he,mul_assoc,←mul_sub,abs_mul,abs_of_pos (density_pos h.base)]
  exact mul_le_mul_of_nonneg_left (ratio_change hL h hd) (density_pos h.base).le

end Feather
end Moat
