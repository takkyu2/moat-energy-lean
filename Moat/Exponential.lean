module

public import Moat.Polynomial
public import Moat.CanonicalTrial

/-! # Finite hard-core exponential and its exact annihilation equation
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset
open scoped ComplexConjugate InnerProductSpace

namespace HC
variable {X : Type} [Fintype X]

def vac (X : Type) : Wave X := basisKet 0

theorem vac_mem : vac X ∈ tail X 0 := by
  rw [mem_tail]
  exact ⟨by simp [vac,Fits,basisKet,Allowed],fun _ _ => Nat.zero_le _⟩

omit [Fintype X] in
@[simp] theorem erase_vac (x : X) : erase x (vac X) = 0 := by
  rw [erase_apply,vac,ann_zero x 0 rfl,map_zero]

def term (A : Op X) (d : ℕ) : Wave X := (d.factorial : ℂ)⁻¹ • (A^d) (vac X)

def series (A : Op X) : Wave X := ∑ d ∈ range (Fintype.card X + 1), term A d

variable {A B : Op X} {x : X}

theorem pow_mem (ha : Poly 1 A) (n : ℕ) : (A^n) (vac X) ∈ tail X n :=
  by simpa only [zero_add] using (ha.pow n).apply_mem vac_mem

theorem term_mem (ha : Poly 1 A) (n : ℕ) : term A n ∈ tail X n :=
  Submodule.smul_mem _ _ (pow_mem ha n)

theorem series_fits (ha : Poly 1 A) : Fits .hard (series A) := by
  have h : series A ∈ tail X 0 :=
    Submodule.sum_mem _ fun i _ => tail_mono (Nat.zero_le i) (term_mem ha i)
  exact (mem_tail.mp h).1

omit [Fintype X] in
@[simp] theorem term_zero (A : Op X) : term A 0 = vac X := by simp [term]

theorem series_vac (ha : Poly 1 A) : series A 0 = 1 := by
  rw [← inner_basis_left,series,inner_sum,sum_eq_single 0]
  · rw [inner_basis_left,term_zero]; simp [vac,basisKet]
  · intro i _ hi
    rw [inner_basis_left]
    by_contra hn
    have := (mem_tail.mp (term_mem ha i)).2 0 (Finsupp.mem_support_iff.mpr hn)
    simp [hi] at this
  · simp

theorem series_pos (ha : Poly 1 A) : 0 < ‖series A‖ := by
  rw [norm_pos_iff]
  intro h
  have := series_vac ha
  simp [h] at this

omit [Fintype X] in
theorem pow_diff (ha : Poly 1 A) (hb : Poly 0 B) (hd : Diff x A B) (n : ℕ) :
    erase x ((A^(n+1)) (vac X)) =
      ((n+1 : ℕ) : ℂ) • empty x (B ((A^n) (vac X))) := by
  induction n with
  | zero =>
    simp [hd _]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,hd,ih,map_smul,map_smul,ha.push,ha.commute hb,
      pow_succ' A n,mul_apply_eq_comp, Nat.cast_succ (n+1),add_smul,one_smul,add_comm]

omit [Fintype X] in
theorem term_diff (ha : Poly 1 A) (hb : Poly 0 B) (hd : Diff x A B) (n : ℕ) :
    erase x (term A (n+1)) = empty x (B (term A n)) := by
  simp only [term,map_smul,pow_diff ha hb hd,smul_smul]
  congr 1
  rw [Nat.factorial_succ,Nat.cast_mul,mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (show ((n+1 : ℕ) : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n),mul_one]

theorem series_diff (ha : Poly 1 A) (hb : Poly 0 B) (hd : Diff x A B) :
    erase x (series A) = empty x (B (series A)) := by
  have he : term A (Fintype.card X+1) = 0 := tail_full (term_mem ha _)
  conv => lhs; rw [series,← add_zero (∑ d ∈ _, _),← he,←sum_range_succ]
  rw [map_sum,sum_range_succ',term_zero,erase_vac,add_zero]
  simp only [term_diff ha hb hd,series,map_sum]

theorem exp_state (ha : Poly 1 A) :
    Fits .hard (unitVec (series A)) ∧ ‖unitVec (series A)‖ = 1 :=
  ⟨(series_fits ha).smul _,unitVec_norm (series_pos ha)⟩

theorem exp_equation (ha : Poly 1 A) (hb : Poly 0 B) (hd : Diff x A B) :
    ann x (unitVec (series A)) = empty x (B (unitVec (series A))) := by
  simp only [unitVec,map_smul,←series_diff ha hb hd,erase_apply,ann_empty (series_fits ha)]

/-- Exact identity in the compressed space. The two terms at site x
come from two derivatives of the exponential in the commuting variables. -/
theorem eliminate_empty {ψ : Wave X} {C : Op X}
    (h : Fits .hard ψ) (hb : Poly 0 B) (hc : Diff x B C)
    (he : ann x ψ = empty x (B ψ)) :
    ann x ψ = B ψ - create x (C ψ + B (B ψ)) := by
  have he' : erase x ψ = empty x (B ψ) := by rw [erase_apply,ann_empty h,he]
  have hi : erase x (B ψ) = empty x (C ψ + B (B ψ)) := by
    rw [hc,he',hb.push,map_add]
  rw [erase_apply,ann_empty (hb.fits h)] at hi
  rw [he,empty_eq (hb.fits h),hi,create_empty]

theorem exp_exact {C : Op X} (ha : Poly 1 A) (hb : Poly 0 B)
    (hd : Diff x A B) (hc : Diff x B C) :
    ann x (unitVec (series A)) =
      B (unitVec (series A)) - create x (C (unitVec (series A)) + B (B (unitVec (series A)))) :=
  eliminate_empty (exp_state ha).1 hb hc (exp_equation ha hb hd)

end HC
end Moat
