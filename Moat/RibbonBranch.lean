module

public import Moat.FiberSum
public import Moat.LZSecond

/-! # Inverting the signed vertical branch of the normal coordinate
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

def side (s : Bool) : Set ℝ := if s then Set.Ioo (-π) 0 else Set.Ioo 0 π
def arg (x w t : ℝ) := 1 - cos x + w*t
def ordinate (s : Bool) (x w t : ℝ) := Contour.sign s * arccos (arg x w t)
def normal (x w y : ℝ) := g (x,y)/w
def valid (x w t : ℝ) := arg x w t ∈ Set.Ioo (-1:ℝ) 1

theorem side_meas (s : Bool) : MeasurableSet (side s) := by
  unfold side
  split <;> exact measurableSet_Ioo

theorem side_mem (s : Bool) : side s ⊆ Set.Icc (-π) π := by
  intro y hy
  have := pi_pos
  unfold side at hy
  split at hy <;> constructor <;> linarith [hy.1,hy.2]

theorem side_inj (s : Bool) : Set.InjOn cos (side s) := by
  unfold side
  split
  · exact Fiber.inj_left.mono Set.Ioo_subset_Icc_self
  · exact strictAntiOn_cos.injOn.mono Set.Ioo_subset_Icc_self

theorem side_sine (hy : y ∈ side s) : sin y ≠ 0 := by
  unfold side at hy
  split at hy
  · have hh := sin_pos_of_pos_of_lt_pi (neg_pos.mpr hy.2) (neg_lt.mp hy.1)
    rw [sin_neg] at hh
    linarith
  exact (sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne'

theorem side_cos (hy : y ∈ side s) : cos y ∈ Set.Ioo (-1:ℝ) 1 := by
  have he := sq_pos_of_ne_zero (side_sine hy)
  have hh := sin_sq_add_cos_sq y
  constructor <;> nlinarith

theorem ordinate_mem (s : Bool) (h : valid x w t) : ordinate s x w t ∈ side s := by
  have hl := arccos_pos.mpr h.2
  have hu := arccos_lt_pi.mpr h.1
  cases s <;> simp only [side,ordinate,Contour.sign,Bool.false_eq_true,↓reduceIte,
    Set.mem_Ioo,one_mul,neg_mul] <;> constructor <;> linarith

theorem normal_arg (hw : 0 < w) (x y : ℝ) :
    arg x w (normal x w y) = cos y := by
  rw [arg,normal,g,mul_div_cancel₀ _ hw.ne']
  ring

theorem valid_normal (hw : 0 < w) (hy : y ∈ side s) (x : ℝ) : valid x w (normal x w y) := by
  rw [valid,normal_arg hw]; exact side_cos hy

theorem ordinate_cos (s : Bool) (h : valid x w t) : cos (ordinate s x w t) = arg x w t := by
  rw [ordinate,cos_sign,cos_arccos h.1.le h.2.le]

theorem ordinate_normal (hw : 0 < w) (hy : y ∈ side s) (x : ℝ) :
    ordinate s x w (normal x w y) = y := by
  have hh := valid_normal hw hy x
  apply side_inj s (ordinate_mem s hh) hy
  rw [ordinate_cos s hh,normal_arg hw]

theorem normal_ordinate (s : Bool) (hw : 0 < w) (h : valid x w t) :
    normal x w (ordinate s x w t) = t := by
  rw [normal,g,ordinate_cos s h,arg]
  field_simp
  ring

theorem normal_inj (s : Bool) (hw : 0 < w) (x : ℝ) : Set.InjOn (normal x w) (side s) :=
  Set.LeftInvOn.injOn (f₁' := ordinate s x w) (fun _ h => ordinate_normal hw h x)

end Ribbon
end Moat
