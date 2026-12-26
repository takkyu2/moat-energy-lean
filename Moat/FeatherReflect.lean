module

public import Moat.FeatherTail

/-! # Folding both numerator orderings onto the same retained leg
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

def leaf (D q : Momentum) (t : ℝ) := 2 * Z q t / a₁ D q t

theorem leaf_test (D : Momentum) (hc : 0 < cost q) :
    Integrable (leaf D q) := by
  refine ((k_integrable D hc).const_mul 2).mono' ?_ (Eventually.of_forall fun t => ?_)
  · have hm : Measurable (leaf D q) := by unfold leaf a₁ a₀ Z radial moved; fun_prop
    exact hm.aestronglyMeasurable
  rw [Real.norm_eq_abs,abs_of_pos (show 0 < leaf D q t from
    div_pos (mul_pos (by norm_num) (radial_pos hc t)) (a₁_pos D hc t)),leaf,←mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (radial_le_one hc _) (by norm_num)) (a₁_pos D hc t).le

theorem fold (D : Momentum) (hc : 0 < cost q) :
    (∫ t, leaf D q t) = nRow D q := by
  let f := leaf D q
  let g (t : ℝ) := f (-(t+shift D q))
  have hf : Integrable f := leaf_test D hc
  have hg : Integrable g := hf.comp_neg.comp_add_right _
  have he : (∫ t, g t) = ∫ t, f t := by
    rw [show g = fun t => (fun z => f (-z)) (t + shift D q) from rfl,
      integral_add_right_eq_self (fun z => f (-z)),integral_neg_eq_self]
  have hh (t : ℝ) : f t + g t = 2*(Zsum D q t/a₁ D q t) := by
    have hd : a₁ D q (-(t+shift D q)) = a₁ D q t := by unfold a₁ a₀ moved;ring
    have hz : Z q (-(t+shift D q)) = Z q (moved D q t) := by rw [Z,radial,neg_sq];rfl
    dsimp only [f,g,leaf]
    rw [hd,hz,Zsum]
    ring
  have hs := integral_add hf hg
  rw [he,show (fun t => f t + g t) = fun t => 2*(Zsum D q t/a₁ D q t) from funext hh,
    integral_const_mul] at hs
  change (∫ t, f t) = ∫ t, Zsum D q t/a₁ D q t
  linarith only [hs]

theorem leaf_chart (D : Momentum) (e : Arc) :
    Integrable (onChart (leaf D) e) chartMeasure ∧
    (∫ u, onChart (leaf D) e u ∂chartMeasure) = ∫ u, chartN e D u ∂chartMeasure := by
  have hm : Measurable (onChart (leaf D) e) := by
    have ha := (continuous_arc e).measurable
    have hb := density_measurable
    unfold onChart leaf a₁ a₀ Z radial moved LZ.shift grad cost J
    fun_prop
  have hh := onChart_finite e hm (fun q hc =>
    ⟨leaf_test D hc,fun t => (div_pos (mul_pos (by norm_num) (radial_pos hc t))
      (a₁_pos D hc t)).le⟩) (fun e => (nRow_integrable D e).congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
        exact congrArg (Contour.density z * ·) (fold D (cost_inside e z hz)).symm))
  refine ⟨hh.1,hh.2.trans ?_⟩
  rw [(chartN_test e D).2]
  exact integral_congr_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact congrArg (Contour.density z * ·) (fold D (cost_inside e z hz)))

end Feather
end Moat
