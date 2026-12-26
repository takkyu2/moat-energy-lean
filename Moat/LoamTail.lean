module

public import Moat.LoamRim

/-! # A vanishing bound uniform in both lattice regularizers
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Loam
open Moat.Orchard
variable {I : Type} {S R : Finset I} {x y : I → ℝ} {C p q a b : ℝ}

variable (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i ∈ S, a ≤ x i) (hy : ∀ i ∈ S, b ≤ y i)
    (hX : ∀ i ∈ S, x i ≤ 1) (hc : 0 ≤ C) (hh : Count S x y C)
local notation "𝑷" => (fun i => potential (x i) (y i))
include ha hb hx hy hX hc hh

theorem middle (hp : 0 < p) (hp' : p ≤ 1)
    (hr : R ⊆ S) (h₁ : ∀ i ∈ R, y i ≤ 1/p) (h₂ : ∀ i ∈ R, p^2 ≤ x i+(y i)^2)
    (hout : ∀ i ∈ R, x i ≤ p^6 ∨ y i ≤ p^6) :
    ∑ i ∈ R, 𝑷 i ≤ 12*C*drift p := by
  rw [←sum_filter_add_sum_filter_not R (fun i => x i ≤ p^6)]
  refine (add_le_add (vertical ha hb hx hy hX hc hh hp hp' ?_ ?_)
    (horizontal ha hb hx hy hX hc hh hp hp' ?_ ?_)).trans_eq (by ring)
  · intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    exact Orchard.mem.mpr ⟨hr h,h',h₁ i h⟩
  · exact fun i hi => h₂ i (mem_filter.mp hi).1
  · intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    exact Orchard.mem.mpr ⟨hr h,hX i (hr h),(hout i h).resolve_left h'⟩
  exact fun i hi => h₂ i (mem_filter.mp hi).1

theorem tail {B : ℝ} (hB : ∀ i ∈ S, y i ≤ B) (hp : 0 < p) (hp' : p ≤ 1)
    (hr : R ⊆ S) (hout : ∀ i ∈ R, y i ≤ 1/p → x i ≤ p^6 ∨ y i ≤ p^6) :
    ∑ i ∈ R, 𝑷 i ≤ 112*C*drift p := by
  have hn (i : I) (hi : i ∈ S) : 0 ≤ potential (x i) (y i) :=
    div_nonneg (nonnegative (ha.trans_le (hx i hi)) (hX i hi) (hb.trans_le (hy i hi)))
      (add_nonneg (ha.le.trans (hx i hi)) (sq_nonneg _))
  have hu : ∑ i ∈ R.filter (fun i => 1/p < y i), 𝑷 i ≤ 20*C*drift p := by
    have hm := high ha hb hx hy hX hc hh hB ((one_le_div hp).mpr hp')
    refine (sum_le_sum_of_subset_of_nonneg (t:=above S y (1/p)) ?_
      (fun i hi _ => hn i (mem_filter.mp hi).1)).trans (hm.trans ?_)
    · exact fun _ hi => mem_filter.mpr ⟨hr (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    rw [div_div_eq_mul_div,div_one,drift]
    have he := log_nonneg ((one_le_div hp).mpr hp')
    linarith only [mul_nonneg (mul_nonneg hc hp.le) he,mul_nonneg hc hp.le]
  rw [←sum_filter_add_sum_filter_not R (fun i => 1/p < y i)]
  simp only [not_lt]
  rw [←sum_filter_add_sum_filter_not (R.filter (fun i => y i ≤ 1/p)) (fun i => x i+(y i)^2 < p^2)]
  refine (add_le_add hu (add_le_add
    ((sum_le_sum_of_subset_of_nonneg (t:=Orchard.block S x y (p^2) p) ?_
      (fun i hi _ => hn i (Orchard.mem.mp hi).1)).trans (small ha hb hx hy hX hc hh hp hp'))
    (middle ha hb hx hy hX hc hh hp hp' ?_ ?_ ?_ ?_))).trans_eq (by unfold drift;ring)
  · intro i hi
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    have hs := hr (mem_filter.mp h).1
    refine Orchard.mem.mpr ⟨hs,by linarith only [h',sq_nonneg (y i)],?_⟩
    nlinarith only [h',ha.trans_le (hx i hs),hp]
  · exact fun _ hi => hr (mem_filter.mp (mem_filter.mp hi).1).1
  · exact fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2
  · exact fun _ hi => le_of_not_gt (mem_filter.mp hi).2
  exact fun i hi => hout i (mem_filter.mp (mem_filter.mp hi).1).1 (mem_filter.mp (mem_filter.mp hi).1).2

end Loam
end Moat
