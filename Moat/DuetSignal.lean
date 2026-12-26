module

public import Moat.DuetTrace

/-! # Exact observables of the sparse signal before normalization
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

def sparse (Q : Site B) (f : Site B → ℝ) (T : Kernel B) := signal (two f) (three Q T)

def level (f : Site B → ℝ) (T : Kernel B) := first f + second T / 2

def strain (t : ℝ) (f : Site B → ℝ) (T : Kernel B) :=
  first (residual t f T) + 2*t^2 * second T

def expense (Q : Site B) (f : Site B → ℝ) (T : Kernel B) :=
  level (push f) (lift Q T)

theorem sparse_cap (Q : Site B) (f : Site B → ℝ) (T : Kernel B) :
    Cap 4 (sparse Q f T) := signal_cap _ _

theorem sparse_vac (Q : Site B) (f : Site B → ℝ) (T : Kernel B) :
    sparse Q f T 0 = 0 := signal_vac _ _

theorem sparse_ann (h : Axis Q) (hf : ∀ p, f (-p) = f p) (hu : Full Q T) (x : Site B) :
    ‖ann x (sparse Q f T)‖^2 = level f T := by
  rw [sparse,one_leg (two_sym hf) (three_sym hu),rate,two_weight,three_weight h,level]

theorem sparse_ga (h : Axis Q) (hf : ∀ p, f (-p) = f p) (hu : Full Q T) (x : Site B) :
    ‖ga x (sparse Q f T)‖^2 = expense Q f T := by
  rw [sparse,one_stencil (two_sym hf) (three_sym hu),rate,two_stencil,three_stencil,
    two_weight,three_weight h,expense,level]

theorem sparse_ga2 (h : Axis Q) (hf : ∀ p, f (-p) = f p) (hu : Full Q T) (x : Site B) :
    ‖ga2 x (sparse Q f T)‖^2 = expense Q (push f) (lift Q T) := by
  rw [sparse,Graft.two_stencil (two_sym hf) (three_sym hu),rate,two_stencil,three_stencil,
    two_stencil,three_stencil,two_weight,three_weight h,expense,level]

theorem sparse_source (h : Axis Q) (hf : ∀ p, f (-p) = f p) (hu : Full Q T)
    (hm : ∑ p, f p = t^2) (ht : 0 ≤ t) (x : Site B) :
    ‖source (sparse Q f T) (tone Q t x) x‖^2 = strain t f T := by
  have he : two f x x = -tone Q t x ^ 2 := by rw [two_diag hm,tone_sq h]
  rw [sparse,diagonal_norm (two_sym hf) (three_sym hu) _ _ he,
    trace_norm h hf,three_weight h,tone_norm h ht,strain]

theorem sparse_bound (h : Axis Q) (hf : ∀ p, f (-p) = f p) (hu : Full Q T)
    (ha : level f T ≤ a^2) (ha' : 0 ≤ a) : ‖sparse Q f T‖ ≤ B*a := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (norm_mass _).trans ?_
  rw [sparse_vac,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,Moat.mass]
  simp_rw [sparse_ann h hf hu]
  refine (sum_le_sum fun _ _ => ha).trans_eq ?_
  simp [sq];ring

end Duet
end Moat
