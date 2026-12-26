module

public import Moat.ScatterLine

/-! # Sharp quadratic cost in the rescaled vertical variable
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

namespace Range
variable (s : Range B r K δ C ε U h D)
include s

omit [NeZero B] in
theorem factor (u : ℝ) :
    r * (ε^2 + (1+ε)^2 + (|u|+ε)^2) ≤ u^2+1 := by
  have ht : ε^2 ≤ ε := by nlinarith [s.tol,s.tol']
  have he : 2*|u| * ε ≤ (u^2+1)*ε := by
    apply mul_le_mul_of_nonneg_right _ s.tol.le
    nlinarith only [sq_nonneg (|u|-1),sq_abs u]
  have hw : ε^2 + (1+ε)^2 + (|u|+ε)^2 ≤ (1+6*ε)*(u^2+1) := by
    linarith only [he,ht,sq_abs u,mul_nonneg s.tol.le (sq_nonneg u)]
  refine (mul_le_mul_of_nonneg_left hw s.rho.le).trans ?_
  rw [←mul_assoc]
  exact mul_le_of_le_one_left (by positivity) s.energy

theorem lower (p : Site B) (hi : |node i| ≤ D) (hj : |node j| ≤ C*|node i|) :
    (node i)^2/4 ≤ price p i j := by
  have hk := pow_le_pow_left₀ (by positivity) (s.head_size hi hj).1 2
  rw [div_pow,sq_abs,sq_abs] at hk
  rw [price,toll,Weave.dispersion,Weave.dispersion,Weave.dispersion]
  linarith only [hk,sq_nonneg (Duet.band p),sq_nonneg (Duet.band (last (Duet.tip B) p (head B i j)))]

theorem upper (hp : Low δ U p) (hi : h ≤ |node i|) (hi' : |node i| ≤ D)
    (hu : u ∈ Atlas.cut K) (hj : |node j - pivot p i u| ≤ step B) :
    r * price p i j ≤ (u^2+1)*(node i)^2 := by
  have h₁ := hp.2.trans (s.low_le hi)
  have h₂ := (s.head_size hi' (s.pivot_node hp hi hu hj)).2
  have h₃ : |Duet.band (other p i j)| ≤ (|u|+ε)*|node i| := by
    have he := abs_sub_abs_le_abs_sub (Duet.band (other p i j)) (|node i| * u)
    rw [abs_mul,abs_abs] at he
    linarith only [he,s.vertical_error hp hi hi' hu hj]
  have hk {a b : ℝ} (he : |a| ≤ b*|node i|) : a^2 ≤ b^2 * node i^2 := by
    have hm := pow_le_pow_left₀ (abs_nonneg _) he 2
    rwa [sq_abs,mul_pow,sq_abs] at hm
  have he : price p i j ≤ (ε^2 + (1+ε)^2 + (|u|+ε)^2)*(node i)^2 := by
    rw [add_mul,add_mul]
    exact add_le_add (add_le_add (hk h₁) (hk h₂)) (hk h₃)
  refine (mul_le_mul_of_nonneg_left he s.rho.le).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (s.factor u) (sq_nonneg _)

end Range
end Scatter
end Moat
