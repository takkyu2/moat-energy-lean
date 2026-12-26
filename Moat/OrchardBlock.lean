module

public import Moat.OrchardLayer

/-! # Two logarithms on consecutive sublevel cuts
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Orchard

variable {I : Type} {S : Finset I} {x y g : I → ℝ} {C p q a b : ℝ}


def block (S : Finset I) (x y : I → ℝ) (p q : ℝ) :=
  under (under S y q) x p

def Count (S : Finset I) (x y : I → ℝ) (C : ℝ) :=
  ∀ p q, 0 < p → 0 < q → ((block S x y p q).card:ℝ) ≤ C*p*q

theorem mem {i : I} : i ∈ block S x y p q ↔ i ∈ S ∧ x i ≤ p ∧ y i ≤ q := by
  simp only [block,under,mem_filter]
  tauto

theorem swap (S : Finset I) (x y : I → ℝ) (p q : ℝ) :
    block S x y p q = block S y x q p := by
  ext
  rw [mem,mem]
  tauto

theorem Count.flip (hh : Count S x y C) : Count S y x C := by
  intro p q hp hq
  rw [swap]
  exact (hh q p hq hp).trans_eq (by ring)

theorem first_log (ha : 0 < a) (hx : ∀ i ∈ S, a ≤ x i)
    (hc : 0 ≤ C) (hh : Count S x y C) (hp : 0 < p) (hq : 0 < q) :
    ∑ i ∈ block S x y p q, log (p/x i) ≤ 2*(C*p*q) := by
  refine (moment (S:=under S y q) ha (fun i hi => hx i (mem_filter.mp hi).1)
    (by positivity : 0 ≤ C*q) ?_ hp).trans_eq (by ring)
  intro r hr
  exact (hh r q hr hq).trans_eq (by ring)

def factor (x y : ℝ) := 1 + log (1/x) + log (max 1 y / y)
def potential (x y : ℝ) := factor x y / (x+y^2)

theorem nonnegative (hx : 0 < p) (hx' : p ≤ 1) (hy : 0 < q) :
    0 ≤ factor p q := by
  have h₁ := log_nonneg ((one_le_div hx).mpr hx')
  have h₂ := log_nonneg ((one_le_div hy).mpr (le_max_right 1 _))
  unfold factor
  positivity

theorem log_factor {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hp : 0 < p) (hq : 0 < q)
    (hy : t ≤ q) :
    factor r t ≤ 1+log (1/p)+log (max 1 q/q) + log (p/r) + log (q/t) := by
  have h₀ : 0 < max 1 q := zero_lt_one.trans_le (le_max_left ..)
  have h₁ : 0 < max 1 t := zero_lt_one.trans_le (le_max_left ..)
  have he := log_le_log h₁ (max_le_max le_rfl hy)
  rw [factor,log_div one_ne_zero hr.ne',log_div h₁.ne' ht.ne',
    log_div one_ne_zero hp.ne',log_div h₀.ne' hq.ne',log_div hp.ne' hr.ne',
    log_div hq.ne' ht.ne']
  linarith only [he]

variable (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i ∈ S, a ≤ x i) (hy : ∀ i ∈ S, b ≤ y i)
    (hX : ∀ i ∈ S, x i ≤ 1) (hc : 0 ≤ C) (hh : Count S x y C)

include ha hb hx hy hc hh

theorem factor_sum (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) :
    ∑ i ∈ block S x y p q, factor (x i) (y i) ≤
      (5+log (1/p)+log (max 1 q/q))*(C*p*q) := by
  have h₁ := first_log ha hx hc hh hp hq
  have h₂ := first_log hb hy hc hh.flip hq hp
  rw [swap] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (hh p q hp hq) (nonnegative hp hp' hq)
  refine (sum_le_sum fun i hi => log_factor (ha.trans_le (hx i (mem.mp hi).1))
    (hb.trans_le (hy i (mem.mp hi).1)) hp hq (mem.mp hi).2.2).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  unfold factor at h₃
  linarith only [h₁,h₂,h₃]

end Orchard
end Moat
