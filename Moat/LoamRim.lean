module

public import Moat.OrchardWeighted

/-! # Uniform estimates on the two thin strips away from a small parabolic box
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Loam
open Moat.Orchard
variable {I : Type} {S R : Finset I} {x y : I → ℝ} {C p q a b : ℝ}

def drift (p : ℝ) := p*(2+log (1/p))

theorem drift_pos (hp : 0 < p) (hp' : p ≤ 1) : 0 < drift p := by
  have := log_nonneg ((one_le_div hp).mpr hp')
  unfold drift
  positivity

theorem strip {n : ℕ} (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 ≤ C) (hn : 1 ≤ n) :
    (5+log (1/p^6))*(C*p^n) ≤ 6*C*drift p := by
  have h := log_nonneg ((one_le_div hp).mpr hp')
  rw [show 1/p^6 = (1/p)^6 by ring,log_pow]
  push_cast
  have hm : p^n ≤ p := by simpa using pow_le_pow_of_le_one hp.le hp' hn
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hc)
    (by positivity : 0 ≤ 5+6*log (1/p))).trans ?_
  unfold drift
  linarith only [mul_nonneg hc hp.le]

variable (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i ∈ S, a ≤ x i) (hy : ∀ i ∈ S, b ≤ y i)
    (hX : ∀ i ∈ S, x i ≤ 1) (hc : 0 ≤ C) (hh : Count S x y C)

include ha hb hx hy hX hc hh

theorem vertical (hp : 0 < p) (hp' : p ≤ 1)
    (hr : R ⊆ Orchard.block S x y (p^6) (1/p)) (hd : ∀ i ∈ R, p^2 ≤ x i+(y i)^2) :
    ∑ i ∈ R, potential (x i) (y i) ≤ 6*C*drift p := by
  refine (annulus ha hb hx hy hX hc hh hr (by positivity) (pow_le_one₀ hp.le hp')
    (by positivity) (by positivity) hd).trans ?_
  rw [max_eq_right ((one_le_div hp).mpr hp'),div_self (by positivity : 1/p ≠ 0),log_one,add_zero]
  exact le_trans (le_of_eq (by field_simp)) (strip (n:=3) hp hp' hc (by decide))

theorem horizontal (hp : 0 < p) (hp' : p ≤ 1)
    (hr : R ⊆ Orchard.block S x y 1 (p^6)) (hd : ∀ i ∈ R, p^2 ≤ x i+(y i)^2) :
    ∑ i ∈ R, potential (x i) (y i) ≤ 6*C*drift p := by
  refine (annulus ha hb hx hy hX hc hh hr zero_lt_one le_rfl
    (by positivity) (by positivity) hd).trans ?_
  rw [max_eq_left (pow_le_one₀ hp.le hp'),div_one,log_one,add_zero]
  exact le_trans (le_of_eq (by field_simp)) (strip (n:=4) hp hp' hc (by decide))

end Loam
end Moat
