module

public import Moat.TubeMargin

/-! # Uniform vertical scale and error margins on compact contour pieces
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

def scale (e : Arc) (z : ℝ) := √(cost (arc e z)) / J (arc e z)

structure Frame (B : ℕ) (β K r τ M w : ℝ) : Prop where
  box : 2 ∣ B
  beta : 0 < β
  beta' : β ≤ 1/3
  size : 1 ≤ K
  rho : 0 < r
  small : r < 1
  tol : 0 < τ
  tol' : τ ≤ 1
  precision : r*(1+4*τ) ≤ 1
  ample : 4*(K+1) ≤ M*margin β
  thickness : 0 < w
  thin : M*w ≤ τ*margin β
  fine : 2*Atlas.step B + (M*w)^2 ≤ τ*margin β*w

namespace Frame
variable (s : Frame B β K r τ M w)
include s

omit [NeZero B] in
theorem pos : 0 < margin β := margin_pos s.beta

omit [NeZero B] in
theorem tiny : margin β ≤ 1 := (margin_le s.beta s.beta').trans (by norm_num)

omit [NeZero B] in
theorem mpos : 0 < M := pos_of_mul_pos_left
  (lt_of_lt_of_le (by linarith [s.size]) s.ample) s.pos.le

omit [NeZero B] in
theorem enough : 4*(K+1) ≤ M := s.ample.trans (mul_le_of_le_one_right s.mpos.le s.tiny)

omit [NeZero B] in
theorem mesh : Atlas.step B ≤ w := by
  have h := mul_le_of_le_one_right s.tol.le s.tiny
  linarith only [s.fine,sq_nonneg (M*w),s.thickness,mul_le_mul_of_nonneg_right
    (h.trans s.tol') s.thickness.le]

omit [NeZero B] in
theorem thin' : M*w ≤ margin β := s.thin.trans (mul_le_of_le_one_left s.pos.le s.tol')

omit [NeZero B] in
theorem active (e : Arc) (hz : z ∈ core β) : margin β ≤ J (arc e z) := by
  linarith only [(both e s.beta hz).2.2.2,s.pos]

omit [NeZero B] in
theorem root (e : Arc) (hz : z ∈ core β) : margin β ≤ √(cost (arc e z)) ∧
    √(cost (arc e z)) ≤ 4 := by
  have ht := s.active e hz
  have hj := s.pos.trans_le ht
  rw [cost]
  constructor
  · rw [le_sqrt s.pos.le (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*π),s.pos,s.tiny,two_le_pi]
  · rw [sqrt_le_iff]
    have hx : J (arc e z) ≤ 1 := abs_sin_le_one _
    exact ⟨by norm_num,by linarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 4*π),
      pi_le_four]⟩

omit [NeZero B] in
theorem scale_pos (e : Arc) (hz : z ∈ core β) : 0 < scale e z :=
  div_pos (s.pos.trans_le (s.root e hz).1) (s.pos.trans_le (s.active e hz))

omit [NeZero B] in
theorem offset (e : Arc) (hz : z ∈ core β) (hu : u ∈ cut K) :
    |w*scale e z*u| + w ≤ M*w := by
  have he := s.scale_pos e hz
  have ht := s.thickness
  have hk : |u| ≤ K := hu.1
  have hl : 1 ≤ M := by linarith [s.enough,s.size]
  have hv : scale e z * |u| ≤ M-1 := by
    rw [scale,div_mul_eq_mul_div,div_le_iff₀ (s.pos.trans_le (s.active e hz))]
    have h₁ := mul_le_mul (s.root e hz).2 hk (abs_nonneg _) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left (s.active e hz) (sub_nonneg.mpr hl)
    linarith only [h₁,h₂,s.ample,s.tiny]
  rw [abs_mul,abs_of_pos (mul_pos ht he),mul_assoc]
  linarith only [mul_le_mul_of_nonneg_left hv ht.le]

omit [NeZero B] in
theorem wide : 1 ≤ M := by linarith [s.enough,s.size]

omit [NeZero B] in
theorem center_mem (e : Arc) (hz : z ∈ core β) : (arc e z).1 ∈ Set.Ico (-π) π := by
  have ht := abs_le.mp (both e s.beta hz).1.1
  exact ⟨by linarith,by linarith⟩

omit [NeZero B] in
theorem vertical_mem (e : Arc) (hz : z ∈ core β) (hu : u ∈ cut K) :
    (arc e z).2 + w*scale e z*u ∈ Set.Ico (-π) π := by
  have ht := abs_le.mp (both e s.beta hz).2.1
  have hv : |w*scale e z*u| < 1 := by
    linarith only [s.offset e hz hu,s.thickness,s.thin',s.tiny]
  exact ⟨by linarith [(abs_lt.mp hv).1],by linarith [(abs_lt.mp hv).2]⟩

omit [NeZero B] in
theorem x_error (hx : |x| ≤ Atlas.step B) : |x| ≤ margin β :=
  hx.trans <| s.mesh.trans <| (le_mul_of_one_le_left s.thickness.le s.wide).trans s.thin'

omit [NeZero B] in
theorem y_error (hz : z ∈ core β) (hu : u ∈ cut K)
    (hy : |y-((arc e z).2+w*scale e z*u)| ≤ Atlas.step B) :
    |y-(arc e z).2| ≤ M*w := by
  have hv := abs_sub_le y ((arc e z).2+w*scale e z*u) (arc e z).2
  rw [add_sub_cancel_left] at hv
  linarith only [s.offset e hz hu,hv,s.mesh,hy]

omit [NeZero B] in
theorem loss (u : ℝ) : r*((|u|+τ)^2+(1+τ)) ≤ u^2+1 := by
  have ht : 2*|u| * τ ≤ (u^2+1)*τ := by
    refine mul_le_mul_of_nonneg_right ?_ s.tol.le
    nlinarith only [sq_nonneg (|u|-1),sq_abs u]
  have hm : (|u|+τ)^2+(1+τ) ≤ (1+4*τ)*(u^2+1) := by
    nlinarith only [ht,mul_nonneg s.tol.le (sq_nonneg u),sq_abs u,s.tol,s.tol']
  refine (mul_le_mul_of_nonneg_left hm s.rho.le).trans ?_
  rw [←mul_assoc]
  exact mul_le_of_le_one_left (by positivity) s.precision

end Frame
end Tube
end Moat
