module

public import Moat.OrchardPotential

/-! # An absolute bound independent of both logarithmic cutoffs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Orchard

variable {I : Type} {S : Finset I} {x y g : I → ℝ} {C p q a b : ℝ}


variable (ha : 0 < a) (hb : 0 < b)
    (hx : ∀ i ∈ S, a ≤ x i) (hy : ∀ i ∈ S, b ≤ y i)
    (hX : ∀ i ∈ S, x i ≤ 1) (hc : 0 ≤ C) (hh : Count S x y C)

def above (S : Finset I) (y : I → ℝ) (p : ℝ) := S.filter (fun i => p < y i)

include ha hb hx hy hX hc hh

theorem high {B : ℝ} (hB : ∀ i ∈ S, y i ≤ B) (hp : 1 ≤ p) :
    ∑ i ∈ above S y p, potential (x i) (y i) ≤ 20*C/p := by
  have hp₀ := zero_lt_one.trans_le hp
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (B/p) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ hp₀] at hn
  clear hp₀
  induction n generalizing p with
  | zero =>
    rw [pow_zero,one_mul] at hn
    have he : above S y p = ∅ := eq_empty_of_forall_notMem fun i hi =>
      (not_lt_of_ge (hB i (mem_filter.mp hi).1)) (hn.trans (mem_filter.mp hi).2)
    rw [he,sum_empty]
    have := zero_lt_one.trans_le hp
    positivity
  | succ n ih =>
    have hp₀ := zero_lt_one.trans_le hp
    rw [pow_succ,mul_assoc] at hn
    have hs : above S y (2*p) ⊆ above S y p := fun i hi =>
      mem_filter.mpr ⟨(mem_filter.mp hi).1,lt_trans (by linarith) (mem_filter.mp hi).2⟩
    have he : above S y p \ above S y (2*p) ⊆ block S x y 1 (2*p) := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
      have h₃ := (mem_filter.mp h₁).1
      exact mem.mpr ⟨h₃,hX i h₃,le_of_not_gt fun h => h₂ (mem_filter.mpr ⟨h₃,h⟩)⟩
    have hu : 1 ≤ 2*p := by linarith
    rw [←sum_sdiff hs]
    refine (add_le_add (annulus ha hb hx hy hX hc hh he zero_lt_one le_rfl
      (by positivity) (by positivity : 0 < p^2) ?_) (ih hu hn)).trans_eq ?_
    · intro i hi
      obtain ⟨h₁,h₂⟩ := mem_filter.mp (mem_sdiff.mp hi).1
      exact (pow_le_pow_left₀ hp₀.le h₂.le 2).trans (le_add_of_nonneg_left (ha.le.trans (hx i h₁)))
    rw [max_eq_right hu,div_self (by positivity : 2*p ≠ 0),div_one,log_one]
    field_simp
    <;> ring

theorem total {B : ℝ} (hB : ∀ i ∈ S, y i ≤ B) :
    ∑ i ∈ S, potential (x i) (y i) ≤ 180*C := by
  have h₁ := small ha hb hx hy hX hc hh zero_lt_one le_rfl
  have h₂ := high ha hb hx hy hX hc hh hB le_rfl
  have he : block S x y (1^2) 1 = S.filter (fun i => y i ≤ 1) := by
    ext i
    rw [mem,mem_filter,one_pow]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hX i h.1,h.2⟩⟩
  rw [he] at h₁
  rw [←sum_filter_add_sum_filter_not S (fun i => y i ≤ 1)]
  simp only [not_le]
  exact (add_le_add h₁ h₂).trans_eq (by norm_num;ring)

end Orchard
end Moat
