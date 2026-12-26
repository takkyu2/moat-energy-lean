module

public import Moat.TubeFrame

/-! # Control of the nonlinear symbol at the rounded contour points
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace Tube
open Moat.Contour
variable {B : ℕ} [NeZero B] {i j : ZMod B}
    {e : Arc} {z u v x y t β δ K r a b w M : ℝ}

open Atlas
variable {τ : ℝ}

namespace Frame
variable (s : Frame B β K r τ M w)
include s

omit [NeZero B] in
theorem sine_bounds (hz : z ∈ core β) (hy : |y-(arc e z).2| ≤ M*w) :
    margin β ≤ |sin y| ∧ |sin y| ≤ (1+τ)*J (arc e z) := by
  have h₁ := abs_sub_abs_le_abs_sub (sin (arc e z).2) (sin y)
  rw [abs_sub_comm] at h₁
  have h₂ := abs_sub_abs_le_abs_sub (sin y) (sin (arc e z).2)
  have he := (abs_sin_sub_sin_le ..).trans hy
  have hc := (both e s.beta hz).2.2.2
  have hm := mul_le_mul_of_nonneg_left (s.active e hz) s.tol.le
  unfold J at hm hc ⊢
  constructor <;> linarith only [h₁,h₂,hc,he,hm,s.thin,s.thin',s.pos]

omit [NeZero B] in
theorem linear (e : Arc) (hz : z ∈ core β) (u : ℝ) :
    |sin (arc e z).2 * (w*scale e z*u)| = w*√(cost (arc e z)) * |u| := by
  rw [abs_mul,abs_mul,abs_of_pos (mul_pos s.thickness (s.scale_pos e hz)),←show
    J (arc e z) = |sin (arc e z).2| from rfl,scale]
  have hp := s.pos.trans_le (s.active e hz)
  field_simp

omit [NeZero B] in
theorem symbol (hz : z ∈ core β) (hu : u ∈ cut K)
    (hx : |x-(arc e z).1| ≤ Atlas.step B)
    (hy : |y-((arc e z).2+w*scale e z*u)| ≤ Atlas.step B) :
    |g (x,y)| ≤ w*√(cost (arc e z))*(|u|+τ) := by
  let X := (arc e z).1
  let Y := (arc e z).2
  let d := w*scale e z*u
  have hg : cos X + cos Y - 1 = 0 :=
    (arc_mem e (Set.Ioo_subset_Icc_self (core_sub s.beta hz))).2.2
  have h₁ : |cos x - cos X| ≤ Atlas.step B := (abs_cos_sub_cos_le ..).trans hx
  have h₂ : |cos y - cos (Y+d)| ≤ Atlas.step B := (abs_cos_sub_cos_le ..).trans hy
  have h₃ : |cos (Y+d) - cos Y + sin Y * d| ≤ (M*w)^2 := by
    refine (cos_taylor Y d).trans ?_
    rw [←sq_abs d]
    exact pow_le_pow_left₀ (abs_nonneg _) (by unfold d; linarith [s.offset e hz hu,s.thickness]) 2
  have ht : |g (x,y) + sin Y*d| ≤ 2*Atlas.step B + (M*w)^2 := by
    change |cos x + cos y - 1 + sin Y*d| ≤ _
    rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> linarith only [h₁,h₂,h₃,hg]
  have h₄ := abs_sub_abs_le_abs_sub (g (x,y)) (-(sin Y*d))
  rw [abs_neg,sub_neg_eq_add] at h₄
  have h₅ : |sin Y*d| = _ := s.linear e hz u
  have h₆ := mul_le_mul_of_nonneg_left (s.root e hz).1 (mul_nonneg s.tol.le s.thickness.le)
  linarith only [h₄,h₅,h₆,s.fine,ht]

omit [NeZero B] in
theorem band_width (hz : z ∈ core β) (hu : u ∈ cut K)
    (hx : |x-(arc e z).1| ≤ Atlas.step B)
    (hy : |y-((arc e z).2+w*scale e z*u)| ≤ Atlas.step B) :
    |g (x,y)| ≤ M*w := by
  refine (s.symbol hz hu hx hy).trans ?_
  rw [mul_assoc,mul_comm M]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ s.enough) s.thickness.le
  have hv : |u| ≤ K := hu.1
  exact mul_le_mul (s.root e hz).2 (add_le_add hv s.tol')
    (add_nonneg (abs_nonneg _) s.tol.le) (by norm_num)

end Frame
end Tube
end Moat
