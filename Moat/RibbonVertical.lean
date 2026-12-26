module

public import Moat.RibbonBranch

/-! # Exact Jacobian on either signed branch of the normal map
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

def slice (F : Momentum → ℝ) (s : Bool) (x : ℝ) := ∫ y in side s, F (x,y)

def vertical (F : Momentum → ℝ) (s : Bool) (x w t : ℝ) : ℝ :=
  if valid x w t then F (x,ordinate s x w t) / |sin (ordinate s x w t)| else 0

theorem image_normal (s : Bool) (hw : 0 < w) (x : ℝ) :
    normal x w '' side s = {t | valid x w t} := by
  ext t
  refine ⟨?_,fun h => ⟨_,ordinate_mem s h,normal_ordinate s hw h⟩⟩
  rintro ⟨y,hy,rfl⟩
  exact valid_normal hw hy x

theorem vertical_exact (s : Bool) (hw : 0 < w) (x : ℝ)
    (hi : IntegrableOn (fun y => F (x,y)) (side s)) :
    Integrable (vertical F s x w) ∧
    (∫ t, vertical F s x w t) = slice F s x / w := by
  let S := {t | valid x w t}
  have hm : MeasurableSet S :=
    (show Continuous (arg x w) by unfold arg; fun_prop).measurable measurableSet_Ioo
  have he : S.indicator (vertical F s x w) = vertical F s x w := by
    funext t
    by_cases h : valid x w t
    · exact Set.indicator_of_mem (show t ∈ S from h) _
    rw [Set.indicator_of_notMem (show t ∉ S from h)]
    simp [vertical,h]
  let D := fun y => -sin y/w
  have hd (y) (_ : y ∈ side s) : HasDerivWithinAt (normal x w) (D y) (side s) y :=
    (((hasDerivAt_cos y).const_add (cos x)).sub_const 1).div_const w |>.hasDerivWithinAt
  have hh : (fun y => |D y| • vertical F s x w (normal x w y)) =ᵐ[MeasureTheory.volume.restrict (side s)]
      (fun y => F (x,y)/w) := by
    filter_upwards [ae_restrict_mem (side_meas s)] with y hy
    simp only [D,smul_eq_mul,abs_div,abs_neg,abs_of_pos hw,vertical,ite_eq_left (valid_normal hw hy x),
      ordinate_normal hw hy x]
    have hn := abs_ne_zero.mpr (side_sine hy)
    field_simp
  constructor
  · rw [←he,integrable_indicator_iff hm,show S = _ from (image_normal s hw x).symm,
      integrableOn_image_iff_integrableOn_abs_deriv_smul (side_meas s) hd (normal_inj s hw x)]
    exact (hi.div_const w).congr hh.symm
  · rw [←he,integral_indicator hm,show S = _ from (image_normal s hw x).symm,
      integral_image_eq_integral_abs_deriv_smul (side_meas s) hd (normal_inj s hw x),
      integral_congr_ae hh,integral_div,slice]

end Ribbon
end Moat
