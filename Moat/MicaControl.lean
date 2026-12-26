module

public import Moat.FiberStability

/-! # Elementary polynomial moduli for paired real expressions
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Mica

open Moat.Fiber
variable {H ρ η α B a b x y u v z : ℝ} {m n : ℕ}


def Pair (H ρ : ℝ) (n : ℕ) (x y : ℝ) :=
  |x| ≤ H^n ∧ |y| ≤ H^n ∧ |x-y| ≤ H^n*ρ

namespace Pair

variable (h : 2 ≤ H) (hr : 0 ≤ ρ)
include h hr

theorem expand (hx : Pair H ρ n x y) (hn : n ≤ m) : Pair H ρ m x y := by
  have hi := pow_le_pow_right₀ (by linarith : 1 ≤ H) hn
  exact ⟨hx.1.trans hi,hx.2.1.trans hi,hx.2.2.trans (mul_le_mul_of_nonneg_right hi hr)⟩

theorem point (hx : |x| ≤ H) (hy : |y| ≤ H) (hd : |x-y| ≤ 2*ρ) :
    Pair H ρ 1 x y := by
  rw [Pair,pow_one]
  exact ⟨hx,hy,hd.trans (mul_le_mul_of_nonneg_right h hr)⟩

theorem product (hx : Pair H ρ n x y) (ha : Pair H ρ m a b) :
    Pair H ρ (n+m+1) (x*a) (y*b) := by
  have hh : 1 ≤ H := by linarith
  have hp : 0 < H := by linarith
  have hi : H^n*H^m ≤ H^(n+m+1) := by
    rw [pow_add _ (n+m),pow_add,pow_one]
    exact le_mul_of_one_le_right (by positivity) hh
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul hx.1 ha.1 (abs_nonneg _) (by positivity)).trans hi
  · rw [abs_mul]
    exact (mul_le_mul hx.2.1 ha.2.1 (abs_nonneg _) (by positivity)).trans hi
  rw [show x*a-y*b = (x-y)*a+y*(a-b) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,pow_succ,pow_add]
  refine (add_le_add (mul_le_mul hx.2.2 ha.1 (abs_nonneg _) (by positivity))
    (mul_le_mul hx.2.1 ha.2.2 (abs_nonneg _) (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ H^n*H^m*ρ)]

theorem plus (hx : Pair H ρ n x y) (ha : Pair H ρ m a b) :
    Pair H ρ (n+m+1) (x+a) (y+b) := by
  have hi : H^n+H^m ≤ H^(n+m+1) := by
    rw [pow_succ]
    have hp : 1 ≤ H := by linarith
    linarith only [pow_le_pow_right₀ hp (Nat.le_add_right n m),
      pow_le_pow_right₀ hp (Nat.le_add_left m n),mul_le_mul_of_nonneg_left h
        (pow_nonneg (zero_le_one.trans hp) (n+m))]
  refine ⟨(abs_add_le ..).trans ((add_le_add hx.1 ha.1).trans hi),
    (abs_add_le ..).trans ((add_le_add hx.2.1 ha.2.1).trans hi),?_⟩
  rw [show x+a-(y+b)=x-y+(a-b) by ring]
  refine (abs_add_le ..).trans ((add_le_add hx.2.2 ha.2.2).trans ?_)
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right hi hr

theorem inverse (hx : Pair H ρ n x y) (hx' : 1 ≤ H*x) (hy' : 1 ≤ H*y) :
    Pair H ρ (n+2) x⁻¹ y⁻¹ := by
  have hp : 0 < H := by linarith
  have hi : H ≤ H^(n+2) := by
    exact le_self_pow₀ (by linarith) (by omega)
  have h₁ : 0 < x := pos_of_mul_pos_right (zero_lt_one.trans_le hx') hp.le
  have h₂ : 0 < y := pos_of_mul_pos_right (zero_lt_one.trans_le hy') hp.le
  have hu : |x⁻¹| ≤ H := by rw [abs_of_pos (by positivity),←one_div];exact (div_le_iff₀ h₁).mpr hx'
  have hv : |y⁻¹| ≤ H := by rw [abs_of_pos (by positivity),←one_div];exact (div_le_iff₀ h₂).mpr hy'
  refine ⟨hu.trans hi,hv.trans hi,?_⟩
  rw [show x⁻¹-y⁻¹ = (y-x)*(x⁻¹*y⁻¹) by field_simp,abs_mul,abs_mul,abs_sub_comm]
  exact (mul_le_mul hx.2.2 (mul_le_mul hu hv (abs_nonneg _) hp.le)
    (by positivity) (by positivity)).trans_eq (by rw [pow_add];ring)

end Pair

end Mica
end Moat
