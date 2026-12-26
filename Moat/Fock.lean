module

public import Moat.Ket
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Untruncated bosonic Fock core

Occupation vectors have the usual factorial normalization. The particle number
constraint will be imposed on states, leaving intermediate creations unrestricted.
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset
open scoped ComplexConjugate InnerProductSpace

abbrev Occ (X : Type) := X → ℕ
abbrev Wave (X : Type) := Occ X →₀ ℂ

variable {X : Type}

def atom (x : X) : Occ X := fun y => if y = x then 1 else 0

@[simp] theorem atom_self (x : X) : atom x x = 1 := by simp [atom]

@[simp] theorem atom_other {x y : X} (h : y ≠ x) : atom x y = 0 := by simp [atom, h]

/-- Annihilation at a site, evaluated on the residual occupation. -/
def ann (x : X) : Module.End ℂ (Wave X) where
  toFun ψ := Finsupp.ofSupportFinite
    (fun m : Occ X => ↑(Real.sqrt ((m x : ℝ) + 1)) * ψ (m + atom x)) (by
      have h := ψ.support.finite_toSet.preimage
        (f := fun m => m + atom x) (add_left_injective (atom x)).injOn
      refine h.subset fun m hm => ?_
      change (↑(Real.sqrt ((m x : ℝ) + 1)) : ℂ) * ψ (m + atom x) ≠ 0 at hm
      exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hm))
  map_add' ψ φ := by ext m; simp [Finsupp.ofSupportFinite_coe, mul_add]
  map_smul' a ψ := by
    ext m
    simp [Finsupp.ofSupportFinite_coe, mul_left_comm]

theorem ann_apply (x : X) (ψ : Wave X) (m : Occ X) :
    ann x ψ m = ↑(Real.sqrt ((m x : ℝ) + 1)) * ψ (m + atom x) := rfl

def cre (x : X) : Module.End ℂ (Wave X) :=
  Finsupp.linearCombination ℂ
    (fun m : Occ X => (↑(Real.sqrt ((m x : ℝ) + 1)) : ℂ) • basisKet (m + atom x))

@[simp] theorem cre_basis (x : X) (m : Occ X) :
    cre x (basisKet m) = (↑(Real.sqrt ((m x : ℝ) + 1)) : ℂ) • basisKet (m + atom x) := by
  simp only [cre, basisKet, Finsupp.linearCombination_single, one_smul]

theorem ann_zero (x : X) (m : Occ X) (hm : m x = 0) : ann x (basisKet m) = 0 := by
  ext k
  have h : m ≠ k + atom x := by
    intro hk
    simp [hk] at hm
  simp [ann_apply, basisKet, h]

@[simp] theorem ann_add_atom (x : X) (m : Occ X) :
    ann x (basisKet (m + atom x)) =
      (↑(Real.sqrt ((m x : ℝ) + 1)) : ℂ) • basisKet m := by
  ext k
  by_cases hm : m = k
  · subst k; simp [ann_apply, basisKet]
  · simp [ann_apply, basisKet, hm]

theorem cre_adj (x : X) (ψ φ : Wave X) : ⟪cre x ψ, φ⟫_ℂ = ⟪ψ, ann x φ⟫_ℂ := by
  rw [ket_expansion ψ, map_sum, sum_inner, sum_inner]
  simp only [map_smul, cre_basis, inner_smul_left, inner_basis_left, ann_apply,
    Complex.conj_ofReal]

theorem ann_adj (x : X) (ψ φ : Wave X) : ⟪ann x ψ, φ⟫_ℂ = ⟪ψ, cre x φ⟫_ℂ := by
  rw [← inner_conj_symm, ← cre_adj, inner_conj_symm]

theorem ann_comm (x y : X) (ψ : Wave X) : ann x (ann y ψ) = ann y (ann x ψ) := by
  ext m
  by_cases h : x = y
  · subst y; rfl
  · simp [ann_apply, h, Ne.symm h, add_right_comm m (atom x) (atom y), mul_left_comm]

theorem split_occ (x : X) (m : Occ X) :
    m x = 0 ∨ ∃ k : Occ X, m = k + atom x := by
  by_cases h : m x = 0
  · exact .inl h
  · refine .inr ⟨m - atom x, ?_⟩
    ext y
    by_cases e : y = x
    · subst y; simp; omega
    · simp [e]

theorem cre_ann_basis (x : X) (m : Occ X) :
    cre x (ann x (basisKet m)) = (m x : ℂ) • basisKet m := by
  rcases split_occ x m with h|⟨k,rfl⟩
  · simp [ann_zero x m h,h]
  · rw [ann_add_atom, map_smul, cre_basis, smul_smul, ← Complex.ofReal_mul,
      ← sq, Real.sq_sqrt (by positivity)]
    simp

theorem ann_cre_basis (x : X) (m : Occ X) :
    ann x (cre x (basisKet m)) = ((m x : ℂ) + 1) • basisKet m := by
  rw [cre_basis, map_smul, ann_add_atom, smul_smul, ← Complex.ofReal_mul,
    ← sq, Real.sq_sqrt (by positivity)]
  simp

theorem ann_cre_same (x : X) (ψ : Wave X) :
    ann x (cre x ψ) = cre x (ann x ψ) + ψ := by
  rw [ket_expansion ψ]
  simp only [map_sum, map_smul, cre_ann_basis, ann_cre_basis, add_smul, one_smul,
    smul_add, sum_add_distrib]

theorem ann_cre_diff {x y : X} (hne : x ≠ y) (ψ : Wave X) :
    ann x (cre y ψ) = cre y (ann x ψ) := by
  rw [ket_expansion ψ, map_sum, map_sum, map_sum, map_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [map_smul]
  congr 1
  rcases split_occ x m with h|⟨k,rfl⟩
  · rw [cre_basis, map_smul, ann_zero x _ (by simp [h,hne]), ann_zero x m h, map_zero, smul_zero]
  · rw [cre_basis, map_smul, add_right_comm k (atom x) (atom y), ann_add_atom,
      ann_add_atom, map_smul, cre_basis]
    simp [hne, hne.symm]
    exact smul_comm _ _ _

theorem ann_cre (x y : X) (ψ : Wave X) :
    ann x (cre y ψ) = cre y (ann x ψ) + if x = y then ψ else 0 := by
  by_cases h : x = y
  · subst y; simp [ann_cre_same]
  · simp [ann_cre_diff h, h]

theorem cre_ann_apply (x : X) (ψ : Wave X) (m : Occ X) :
    cre x (ann x ψ) m = (m x : ℂ) * ψ m := by
  rw [← inner_basis_left, ← ann_adj, ← cre_adj, cre_ann_basis]
  simp [inner_smul_left]

theorem ann_norm_sq (x : X) (ψ : Wave X) :
    ‖ann x ψ‖ ^ 2 = ∑ m ∈ ψ.support, (m x : ℝ) * ‖ψ m‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← cre_adj]
  change (pairing _ _).re = _
  simp only [pairing, cre_ann_apply, map_mul, Complex.conj_natCast, mul_assoc, Complex.re_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]

theorem cre_cre_ann_ann (x : X) (ψ : Wave X) :
    cre x (cre x (ann x (ann x ψ))) = cre x (ann x (cre x (ann x ψ))) - cre x (ann x ψ) := by
  rw [ann_cre_same, map_add, add_sub_cancel_right]

theorem double_norm_sq (x : X) (ψ : Wave X) :
    ‖ann x (ann x ψ)‖ ^ 2 =
      ∑ m ∈ ψ.support, ((m x : ℝ) * (m x - 1 : ℝ)) * ‖ψ m‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← cre_adj, ← cre_adj, cre_cre_ann_ann]
  change (pairing _ _).re = _
  simp only [pairing, Finsupp.sub_apply, cre_ann_apply, Complex.re_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

section Particle
variable [Fintype X]
def number (m : Occ X) : ℕ := ∑ x, m x

@[simp] theorem number_add (m k : Occ X) : number (m + k) = number m + number k :=
  sum_add_distrib

@[simp] theorem number_atom (x : X) : number (atom x) = 1 := by simp [number, atom]
@[simp] theorem number_zero : number (0 : Occ X) = 0 := by simp [number]

def Fixed (N : ℕ) (ψ : Wave X) : Prop := ∀ m ∈ ψ.support, number m = N

theorem fixed_basis (m : Occ X) : Fixed (number m) (basisKet m) := by
  simp [Fixed, basisKet]

theorem total_number (ψ : Wave X) :
    ∑ x, ‖ann x ψ‖ ^ 2 = ∑ m ∈ ψ.support, (number m : ℝ) * ‖ψ m‖ ^ 2 := by
  simp_rw [ann_norm_sq]
  rw [sum_comm]
  simp [number, sum_mul]

theorem Fixed.mass {ψ : Wave X} {N : ℕ} (h : Fixed N ψ) :
    ∑ x, ‖ann x ψ‖ ^ 2 = (N : ℝ) * ‖ψ‖ ^ 2 := by
  rw [total_number, norm_ket_sq, mul_sum]
  exact sum_congr rfl fun m hm => by rw [h m hm]

theorem Fixed.ann {ψ : Wave X} {N : ℕ} (h : Fixed N ψ) (x : X) :
    Fixed (N - 1) (Moat.ann x ψ) := by
  intro m hm
  rw [Finsupp.mem_support_iff, ann_apply] at hm
  have he := h (m + atom x) (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hm))
  simp at he
  omega

theorem Fixed.cre {ψ : Wave X} {N : ℕ} (h : Fixed N ψ) (x : X) :
    Fixed (N + 1) (Moat.cre x ψ) := by
  intro m hm
  by_contra hx
  rw [Finsupp.mem_support_iff] at hm
  apply hm
  rw [← inner_basis_left, ← ann_adj]
  rcases split_occ x m with h0|⟨k,rfl⟩
  · simp [ann_zero x m h0]
  · have hk : ψ k = 0 := by
      by_contra hn
      exact hx (by simp [h _ (Finsupp.mem_support_iff.mpr hn)])
    rw [ann_add_atom, inner_smul_left, inner_basis_left, hk, mul_zero]
end Particle

end Moat
