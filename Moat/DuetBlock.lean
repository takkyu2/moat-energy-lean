module

public import Moat.DuetSignal

/-! # From real momentum coefficients to a normalized finite block
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Duet
open Moat.Graft
variable {B : ℕ} [NeZero B] {Q p q x : Site B} {a b c d t n : ℝ}
    {f : Site B → ℝ} {T : Site B → Site B → ℝ}

variable {A D G H v : ℝ} {R : ℕ}

def overhead (B : ℕ) (A : ℝ) := 1 + 400000*(B*A)

def leakage (B : ℕ) (t A D : ℝ) :=
  overhead B A * D + 400000*A^2 + 200000*t^2*(B*A)^2

def test (Q : Site B) (f : Site B → ℝ) (T : Kernel B) := Graft.block (sparse Q f T)

theorem test_unit (Q : Site B) (f : Site B → ℝ) (T : Kernel B) : ‖test Q f T‖ = 1 :=
  block_unit (sparse_vac Q f T)

theorem growth_bound (h : Axis Q) (hf : ∀ p, f (-p) = f p) (hu : Full Q T)
    (ha : level f T ≤ A^2) (ha' : 0 ≤ A) : growth (sparse Q f T) ≤ overhead B A :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (sparse_bound h hf hu ha ha') (by norm_num))

theorem overhead_nonneg (B : ℕ) (ha : 0 ≤ A) : 0 ≤ overhead B A := by unfold overhead; positivity

theorem test_ann (h : Axis Q) (hf : ∀ p, f (-p) = f p) (hu : Full Q T)
    (ha : level f T ≤ A^2) (ha' : 0 ≤ A) (x : Site B) :
    ‖ann x (test Q f T)‖ ≤ overhead B A * A := by
  refine (block_ann (sparse_cap Q f T) (sparse_vac Q f T) x).trans ?_
  exact mul_le_mul (growth_bound h hf hu ha ha')
    (le_of_sq_le_sq ((sparse_ann h hf hu x).le.trans ha) ha')
    (norm_nonneg _) (overhead_nonneg B ha')

theorem test_ga (h : Axis Q) (hf : ∀ p, f (-p) = f p) (hu : Full Q T)
    (ha : level f T ≤ A^2) (ha' : 0 ≤ A)
    (hg : expense Q f T ≤ G^2) (hg' : 0 ≤ G) (x : Site B) :
    ‖ga x (test Q f T)‖ ≤ overhead B A * G := by
  refine (block_ga (sparse_cap Q f T) (sparse_vac Q f T) x).trans ?_
  exact mul_le_mul (growth_bound h hf hu ha ha')
    (le_of_sq_le_sq ((sparse_ga h hf hu x).le.trans hg) hg')
    (norm_nonneg _) (overhead_nonneg B ha')

theorem test_ga2 (h : Axis Q) (hf : ∀ p, f (-p) = f p) (hu : Full Q T)
    (ha : level f T ≤ A^2) (ha' : 0 ≤ A)
    (hg : expense Q (push f) (lift Q T) ≤ H^2) (hg' : 0 ≤ H) (x : Site B) :
    ‖ga2 x (test Q f T)‖ ≤ overhead B A * H := by
  refine (block_ga2 (sparse_cap Q f T) (sparse_vac Q f T) x).trans ?_
  exact mul_le_mul (growth_bound h hf hu ha ha')
    (le_of_sq_le_sq ((sparse_ga2 h hf hu x).le.trans hg) hg')
    (norm_nonneg _) (overhead_nonneg B ha')

theorem test_contact (h : Axis Q) (hf : ∀ p, f (-p) = f p) (hu : Full Q T)
    (hm : ∑ p, f p = t^2) (ht : 0 ≤ t)
    (ha : level f T ≤ A^2) (ha' : 0 ≤ A)
    (hd : strain t f T ≤ D^2) (hd' : 0 ≤ D) (x : Site B) :
    ‖coincide (tone Q t x) x (test Q f T)‖ ≤ leakage B t A D := by
  refine (block_contact (sparse_cap Q f T) (sparse_vac Q f T) _ x).trans ?_
  rw [defect,tone_norm h ht,sparse_ann h hf hu,leakage]
  exact add_le_add (add_le_add (mul_le_mul (growth_bound h hf hu ha ha')
    (le_of_sq_le_sq ((sparse_source h hf hu hm ht x).le.trans hd) hd')
    (norm_nonneg _) (overhead_nonneg B ha')) (mul_le_mul_of_nonneg_left ha (by norm_num)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (sparse_bound h hf hu ha ha') 2)
      (by positivity))

end Duet
end Moat
