module

public import Moat.AtlasSum

/-! # Upper quadrature for the vertical Cauchy integral in a translated chart
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Shear
open Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L}
    {x y a b c d t e δ u v : ℝ}


def line (d a b y : ℝ) := 1/((a+b*y)^2+d)

theorem quadratic (_hδ : 0 < δ) (he : 0 ≤ e) (he' : e ≤ 1)
    (hd : δ^2 ≤ d) (h : |v-u| ≤ e*δ) :
    v^2+d ≤ (1+2*e)*(u^2+d) := by
  have hu : |v| ≤ |u| + e*δ := by linarith only [abs_sub_abs_le_abs_sub v u,h]
  have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,add_sq,sq_abs,mul_pow] at hv
  have hn : 2 * |u| * δ ≤ u^2+δ^2 := by
    have := sq_nonneg (|u|-δ)
    rw [sub_sq,sq_abs] at this
    linarith
  linarith only [hv,mul_le_mul_of_nonneg_left hn he,
    mul_le_mul_of_nonneg_right (pow_le_of_le_one he he' (by decide : 2 ≠ 0)) (sq_nonneg δ),
    mul_le_mul_of_nonneg_left hd he,mul_nonneg he (sq_nonneg u)]

theorem translated (hd : 0 < d) (a : ℝ) (hb : b ≠ 0) :
    Integrable (fun y => |b| * line d a b y) ∧ (∫ y, |b| * line d a b y) ≤ π/√d := by
  have h := Contour.resolvent_integrable hd
  have h₁ (x : ℝ) (_ : x ∈ Set.univ) :
      HasDerivWithinAt (fun y => a+b*y) b Set.univ x := by
    simpa using ((hasDerivAt_id' x).const_mul b |>.const_add a).hasDerivWithinAt (s:=Set.univ)
  have h₂ : Set.InjOn (fun y => a+b*y) Set.univ :=
    fun _ _ _ _ he => mul_left_cancel₀ hb (add_left_cancel he)
  have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ h₁ h₂ _).mp h.integrableOn
  have hu := setIntegral_le_integral (s:=(fun y => a+b*y) '' Set.univ) h
    (Eventually.of_forall fun _ => by positivity)
  rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ h₁ h₂,
    Contour.resolvent_integral hd,setIntegral_univ] at hu
  rw [integrableOn_univ] at hi
  exact ⟨hi,hu⟩

omit [NeZero L] in
theorem drift (h : x ∈ cell i) : |x-node i| ≤ step L :=
  (abs_of_nonneg (sub_nonneg.mpr h.1)).trans_le (by linarith only [h.2])

theorem vertical (hδ : 0 < δ) (he : 0 ≤ e) (he' : e ≤ 1)
    (hd : δ^2 ≤ d) (hs : step L ≤ e*δ) (a : ℝ) (hb : b ≠ 0) (hb' : |b| ≤ 1) :
    step L * ∑ j : ZMod L, line d a b (node j) ≤ (1+2*e) * (π/√d) / |b| := by
  have hd' := (sq_pos_of_pos hδ).trans_le hd
  have hf := translated hd' a hb
  rw [le_div_iff₀ (abs_pos.mpr hb),mul_assoc,sum_mul]
  have hi := mul_le_mul_of_nonneg_left hf.2 (by positivity : 0 ≤ 1+2*e)
  rw [←integral_const_mul] at hi
  refine le_trans (upper (hf.1.const_mul _) (fun x => by unfold line; positivity) ?_) hi
  intro j x hx
  have ht : |(a+b*x) - (a+b*node j)| ≤ e*δ := by
    rw [add_sub_add_left_eq_sub,←mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb').trans ((drift hx).trans hs)
  rw [mul_comm _ |b|,mul_left_comm (1+2*e)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [line,line,←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact quadratic hδ he he' hd ht

end Shear
end Moat
