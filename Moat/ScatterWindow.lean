module

public import Moat.Scatter

/-! # Scalar cutoff choices and deterministic angular errors
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Scatter
open Moat.Atlas Moat.Weave
variable {B : ℕ} [NeZero B] {p k : Site B} {i j : ZMod B}
    {r K δ C ε U h D x y a b u : ℝ}

structure Range (B : ℕ) (r K δ C ε U h D : ℝ) : Prop where
  box : 4 ∣ B
  rho : 0 < r
  small : r < 1
  cut : 1 ≤ K
  axis : 0 < δ
  axis' : δ ≤ 1
  slope : 1 ≤ C
  wide : K+4 ≤ C*δ
  tol : 0 < ε
  tol' : ε ≤ 1/2
  trim : 3*K*ε ≤ 1
  energy : r*(1+6*ε) ≤ 1
  thick : 0 < U
  low : U ≤ ε*h
  mesh : step B ≤ (1-r)*h
  fine : 2*step B ≤ ε*h
  span : 4*h ≤ D
  narrow : 4*C*D ≤ δ
  quadratic : 2*C^2*D ≤ ε

variable (s : Range B r K δ C ε U h D)

namespace Range
include s

omit [NeZero B] in
theorem even : 2 ∣ B := dvd_trans (by decide : 2 ∣ 4) s.box

omit [NeZero B] in
theorem hpos : 0 < h := pos_of_mul_pos_right (s.thick.trans_le s.low) s.tol.le

omit [NeZero B] in
theorem Dpos : 0 < D := by linarith [s.hpos,s.span]

omit [NeZero B] in
theorem Dsmall : D ≤ 1 := by nlinarith [s.Dpos,s.slope,s.narrow,s.axis']

omit [NeZero B] in
theorem cpos : 0 < C := by linarith [s.slope]

omit [NeZero B] in
theorem strip (hx : x ≤ D) : C*x ≤ δ/4 := by
  linarith only [mul_le_mul_of_nonneg_left hx s.cpos.le,s.narrow]

omit [NeZero B] in
theorem low_le (hx : h ≤ x) : U ≤ ε*x := s.low.trans (mul_le_mul_of_nonneg_left hx s.tol.le)

omit [NeZero B] in
theorem mesh_le (hx : h ≤ x) : step B ≤ ε*x/2 := by
  linarith only [s.fine,mul_le_mul_of_nonneg_left hx s.tol.le]

omit [NeZero B] in
theorem square (hx : x ≤ D) (hy : |y| ≤ C*x) : y^2 ≤ ε*x/2 := by
  have hp := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hy) s.cpos
  have he := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs,mul_pow] at he
  have hu := (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*C^2)).trans s.quadratic
  linarith only [he,mul_le_mul_of_nonneg_right hu hp]

theorem base_le (hp : Low δ U p) (hi : h ≤ |node i|) :
    |base p i| ≤ 2*|node i| := by
  have he : |base p i - Duet.band p| ≤ |node i| := by
    rw [node_band s.even,base,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub]
    simpa only [add_sub_cancel_left] using abs_cos_sub_cos_le
      (node p.1 + node i) (node p.1)
  have hu := mul_le_mul_of_nonneg_right s.tol' (abs_nonneg (node i))
  linarith only [abs_sub_abs_le_abs_sub (base p i) (Duet.band p),hp.2,s.low_le hi,hu,he,
    abs_nonneg (node i)]

theorem head_error (hi : |node i| ≤ D) (hj : |node j| ≤ C*|node i|) :
    |Duet.band (head B i j) + node i| ≤ ε*|node i| := by
  have hx := (cos_taylor (π/2) (node i)).trans
    (s.square hi (le_mul_of_one_le_left (abs_nonneg _) s.slope))
  have hy := (cos_taylor 0 (node j)).trans (s.square hi hj)
  rw [cos_pi_div_two,sin_pi_div_two,one_mul,sub_zero] at hx
  rw [cos_zero,sin_zero,zero_mul,add_zero,zero_add] at hy
  rw [head_band s.box,show cos (π/2 + node i) + cos (node j) - 1 + node i =
      (cos (π/2 + node i) + node i) + (cos (node j) - 1) by ring]
  exact (abs_add_le ..).trans ((add_le_add hx hy).trans_eq (by ring))

theorem head_size (hi : |node i| ≤ D) (hj : |node j| ≤ C*|node i|) :
    |node i|/2 ≤ |Duet.band (head B i j)| ∧
      |Duet.band (head B i j)| ≤ (1+ε)*|node i| := by
  have he := s.head_error hi hj
  have h₁ := abs_sub_abs_le_abs_sub (Duet.band (head B i j)) (-node i)
  have h₂ := abs_sub_abs_le_abs_sub (-node i) (Duet.band (head B i j))
  rw [abs_neg,sub_neg_eq_add] at h₁
  rw [abs_neg,abs_sub_comm,sub_neg_eq_add] at h₂
  constructor <;> linarith only [he,h₁,h₂,mul_le_mul_of_nonneg_right s.tol' (abs_nonneg (node i))]

end Range
end Scatter
end Moat
