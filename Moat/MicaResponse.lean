module

public import Moat.MicaControl

/-! # Explicit modulus for both coefficients of the normal return
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mica

open Moat.Fiber
variable {H ρ η α B a b x y u v z : ℝ} {m n : ℕ}


theorem lower (hH : 0 < H) (ha : 1 ≤ H*a) : 1 ≤ H*(4*π*a) := by
  have hv := mul_le_mul_of_nonneg_right pi_gt_three.le (zero_le_one.trans ha)
  linarith only [hv,ha]

variable (h : 16 ≤ H) (hr : 0 ≤ ρ)
include h hr

theorem sine (hx : Pair H ρ 1 x y) : Pair H ρ 3 (4*π*x) (4*π*y) := by
  have hv : 2 ≤ H := by linarith
  have hi : |4*π| ≤ H := by rw [abs_of_pos (by positivity)];linarith only [pi_lt_four,h]
  exact Pair.product hv hr (Pair.point hv hr hi hi (by rw [sub_self,abs_zero];positivity)) hx

theorem denominator_pair (hx : Pair H ρ 1 x u) (hy : Pair H ρ 1 y z) :
    Pair H ρ 7 (y^2+4*π*x) (z^2+4*π*u) := by
  have hv : 2 ≤ H := by linarith
  rw [sq,sq]
  exact Pair.plus hv hr (Pair.product hv hr hy hy) (sine h hr hx)

theorem response (hx : Pair H ρ 1 x u) (hy : Pair H ρ 1 y z)
    (hx₀ : 1 ≤ H*x) (hu₀ : 1 ≤ H*u) :
    Pair H ρ 11 (resp (4*π*x) y) (resp (4*π*u) z) := by
  have hv : 2 ≤ H := by linarith
  have hp : 0 < H := by linarith
  have hd := denominator_pair h hr hx hy
  rw [resp,resp,div_eq_mul_inv,div_eq_mul_inv]
  exact Pair.product hv hr hy (Pair.inverse hv hr hd
    (by rw [mul_add]; exact le_add_of_nonneg_of_le (by positivity) (lower hp hx₀))
    (by rw [mul_add]; exact le_add_of_nonneg_of_le (by positivity) (lower hp hu₀)))

theorem both (ha : Pair H ρ 1 a u) (hb : Pair H ρ 1 b z)
    (hx : Pair H ρ 1 x u) (hy : Pair H ρ 1 y z)
    (ha₀ : 1 ≤ H*a) (hx₀ : 1 ≤ H*x) (hu₀ : 1 ≤ H*u) (o : Bool) :
    Pair H ρ 35 (amount o a b x y) (amount o u z u z) := by
  have hv : 2 ≤ H := by linarith
  have hp : 0 < H := by linarith
  cases o
  · have hh := response h hr ha hb ha₀ hu₀
    simp only [amount,Bool.false_eq_true,↓reduceIte,sq]
    exact Pair.expand hv hr (Pair.product hv hr hh hh) (by decide)
  have hn : Pair H ρ 0 1 1 := by simp [Pair,hr]
  have hs := Pair.product hv hr hb (response h hr hx hy hx₀ hu₀)
  have hm : Pair H ρ 13 (-(b * resp (4*π*x) y)) (-(z * resp (4*π*u) z)) := by
    rw [Pair,abs_neg,abs_neg,neg_sub_neg,abs_sub_comm]
    exact hs
  have hi := Pair.plus hv hr hn hm
  simp only [amount,ite_true,sq,div_eq_mul_inv,sub_eq_add_neg]
  exact Pair.product hv hr (Pair.product hv hr hi hi)
    (Pair.inverse hv hr (sine h hr ha) (lower hp ha₀) (lower hp hu₀))

end Mica
end Moat
