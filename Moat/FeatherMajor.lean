module

public import Moat.FeatherSheet

/-! # Dominating the single-leg mesh error by the positive row itself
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

theorem chart_abs (d : Momentum → ℝ) (e : Arc) (D : Momentum)
    (hz : u.1 ∈ Set.Ioo (0:ℝ) 1) :
    |chart d e D u| ≤ chart (fun v => |d v|) e D u := by
  have hc := cost_inside e u.1 hz
  have ht := div_pos (mul_pos (show (0:ℝ)<2 by norm_num) (radial_pos hc u.2))
    (a₁_pos D hc u.2)
  have hh : 0 ≤ onChart (leaf D) e u := mul_nonneg (density_pos hz).le ht.le
  have hk : 0 ≤ chartK e D u :=
    mul_nonneg (density_pos hz).le (one_div_pos.mpr (a₁_pos D hc _)).le
  unfold chart
  refine (abs_add_le ..).trans ?_
  rw [abs_of_nonneg hh,abs_mul,abs_of_nonneg hk]

theorem margin (h : Patch x L α B w e u D P j) (d : Momentum → ℝ) :
    Contour.density u.1*x^19 ≤ chart (fun v => |d v|) e D u := by
  have hx := h.pos
  have ha := hx.trans_le (lower_limit h)
  refine le_trans (b:=onChart (leaf D) e u) ?_ (le_add_of_nonneg_right
    (mul_nonneg (abs_nonneg _) (mul_nonneg (density_pos h.base).le (one_div_pos.mpr ha).le)))
  refine mul_le_mul_of_nonneg_left ?_ (density_pos h.base).le
  rw [leaf,le_div_iff₀ ha]
  refine (mul_le_mul_of_nonneg_left (high_limit h) (pow_nonneg hx.le 19)).trans ?_
  rw [show x^19*(1/x^15) = x^4 by field_simp]
  linarith only [z_floor h,pow_pos hx 4]

theorem dominate (hL : 4 ∣ L) (h : Scale x L α B w) (hd : Tame (1/x) d)
    (e : Arc) (D : Momentum) (hz : u.1 ∈ Set.Ioo (0:ℝ) 1) :
    ‖sheet e w (entry (L:=L) x α B w d) (D,u)‖ ≤ major d e D u := by
  rw [Real.norm_eq_abs,major,two_mul]
  have hh := chart_abs d e D hz
  by_cases hn : sheet e w (entry (L:=L) x α B w d) (D,u) = 0
  · have hp := (abs_nonneg _).trans hh
    rw [hn,abs_zero]
    exact add_nonneg hp hp
  obtain ⟨j,P,hj,hP,hN⟩ := sheet_hit h hz (fun _ _ he => (active he).1) hn
  have he : Patch x L α B w e u D P j := ⟨hP,hj,(active hN).2⟩
  have ht := (precision hL he hd).trans (margin he d)
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans ht)).trans
    (add_le_add le_rfl hh)

theorem slices (hw : 0 < w) (W : Site L → Site L → ℝ) (e : Arc) (D : Momentum) :
    Integrable (fun u => sheet e w W (D,u)) chartMeasure := by
  unfold sheet Offset.atom
  exact integrable_finsetSum _ fun j _ => (grid_integrable e hw (W j)).const_mul (mask w j D)

theorem restricted (h : Scale x L α B w) (hL : 4 ∣ L) (hd : Tame (1/x) d)
    (e : Arc) (hz : u.1 ∈ Set.Ioo (0:ℝ) 1) (ht : Offset.inner α B (D,u)) :
    |sheet e w (entry (L:=L) x α B w d) (D,u) - chart d e D u| ≤ x^19 := by
  obtain ⟨j,P,hP⟩ := inner_both h e hz ht
  exact (precision hL hP.toPatch hd).trans (mul_le_of_le_one_left
    (pow_nonneg h.pos.le _) ((le_abs_self _).trans (density_bound hz)))

end Feather
end Moat
