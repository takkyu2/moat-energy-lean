module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-! # Algebraic Hilbert space of occupation amplitudes

The basis may be infinite. All sums below are finite on the algebraic domain.
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset
open scoped ComplexConjugate InnerProductSpace

variable {ι : Type}

def pairing (x y : ι →₀ ℂ) : ℂ := ∑ i ∈ y.support, conj (x i) * y i

theorem pairing_eq_sum (x y : ι →₀ ℂ) (s : Finset ι) (h : y.support ⊆ s) :
    pairing x y = ∑ i ∈ s, conj (x i) * y i := by
  refine sum_subset h fun i _ hi => ?_
  simp [Finsupp.notMem_support_iff.mp hi]

theorem pairing_self (x : ι →₀ ℂ) :
    (pairing x x).re = ∑ i ∈ x.support, Complex.normSq (x i) := by
  simp [pairing, Complex.re_sum, Complex.normSq_apply]

@[instance_reducible] def ketCore (ι : Type) : InnerProductSpace.Core ℂ (ι →₀ ℂ) where
  inner := pairing
  conj_inner_symm x y := by
    change conj (pairing y x) = pairing x y
    rw [pairing_eq_sum _ _ (x.support ∪ y.support) subset_union_left,
      pairing_eq_sum x y _ (subset_union_right (s₁ := x.support))]
    simp [map_sum, mul_comm]
  re_inner_nonneg x := by
    change 0 ≤ (pairing x x).re
    rw [pairing_self]
    exact sum_nonneg fun i _ => Complex.normSq_nonneg _
  add_left x y z := by simp [pairing, add_mul, sum_add_distrib]
  smul_left x y c := by simp [pairing, mul_assoc, mul_sum]
  definite x h := by
    have h' := pairing_self x
    rw [h, Complex.zero_re] at h'
    ext i
    by_cases hi : i ∈ x.support
    · exact Complex.normSq_eq_zero.mp
        ((sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (x j))).mp h'.symm i hi)
    · exact Finsupp.notMem_support_iff.mp hi

scoped instance ketNorm (ι : Type) : NormedAddCommGroup (ι →₀ ℂ) :=
  (ketCore ι).toNormedAddCommGroup

scoped instance ketInner (ι : Type) : InnerProductSpace ℂ (ι →₀ ℂ) :=
  InnerProductSpace.ofCore (ketCore ι).toCore

theorem inner_ket (x y : ι →₀ ℂ) : ⟪x, y⟫_ℂ = pairing x y := rfl

theorem norm_ket_sq (x : ι →₀ ℂ) :
    ‖x‖ ^ 2 = ∑ i ∈ x.support, ‖x i‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  change (pairing x x).re = _
  simp only [pairing_self, Complex.normSq_eq_norm_sq]

def basisKet (i : ι) : ι →₀ ℂ := Finsupp.single i 1

@[simp] theorem inner_basis_right (x : ι →₀ ℂ) (i : ι) :
    ⟪x, basisKet i⟫_ℂ = conj (x i) := by
  simp [inner_ket, pairing, basisKet]

@[simp] theorem inner_basis_left (i : ι) (x : ι →₀ ℂ) :
    ⟪basisKet i, x⟫_ℂ = x i := by
  rw [← inner_conj_symm, inner_basis_right, starRingEnd_self_apply]

@[simp] theorem basisKet_norm (i : ι) : ‖basisKet i‖ = 1 := by
  have h : ‖basisKet i‖ ^ 2 = 1 := by
    simp [norm_ket_sq, basisKet]
  nlinarith [norm_nonneg (basisKet i)]

theorem ket_expansion (x : ι →₀ ℂ) : x = ∑ i ∈ x.support, x i • basisKet i := by
  ext j
  simp [basisKet, Finsupp.single_apply, apply_ite,
    Finsupp.mem_support_iff]

end Moat
