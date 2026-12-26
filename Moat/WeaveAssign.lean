module

public import Moat.WeaveSmooth

/-! # Quadratic estimates for conditional scattering distributions
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Weave
open Moat.Duet
variable {B : ℕ} [NeZero B] {Q p q r : Site B} {a b c d t n : ℝ}
    {f : Site B → ℝ} {A C P : Kernel B}

def assign (t : ℝ) (f : Site B → ℝ) (P : Kernel B) (p k : Site B) :=
  t*f p * P p k

def moment (w v : Site B → ℝ) := volume B * ∑ k, w k * v k^2

def rate (Q p : Site B) (P : Kernel B) := moment (toll Q dispersion p) (P p)

theorem assign_row (hp : ∀ p, f p ≠ 0 → ∑ k, P p k = 1) (t : ℝ) (p : Site B) :
    row (assign t f P) p = t*f p := by
  simp only [row,assign,←mul_sum]
  by_cases he : f p = 0
  · simp [he]
  rw [hp p he,mul_one]

omit [NeZero B] in
theorem assign_nonneg (ht : 0 ≤ t) (hf : ∀ p, 0 ≤ f p) (hp : ∀ p k, 0 ≤ P p k)
    (p k : Site B) : 0 ≤ assign t f P p k := mul_nonneg (mul_nonneg ht (hf p)) (hp p k)

theorem assign_cost (Q : Site B) (t : ℝ) (f : Site B → ℝ) (P : Kernel B) :
    budget Q (assign t f P) = volume B * ∑ p, (t*f p)^2 * rate Q p P := by
  simp only [budget,price,assign,rate,moment,mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun k _ => by ring

theorem assign_size (hp : ∀ p, f p ≠ 0 → moment (fun _ => 1) (P p) ≤ a) (t : ℝ) :
    Duet.second (assign t f P) ≤ t^2 * Duet.first f * a := by
  rw [Duet.second,sum_comm,Duet.first]
  have he : (volume B)^2 * ∑ p, ∑ k, assign t f P p k^2 =
      volume B * ∑ p, (t*f p)^2 * moment (fun _ => 1) (P p) := by
    simp only [assign,moment,mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun k _ => by ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (g := fun p => (t*f p)^2 * a)
    (fun p _ => ?_)) (volume_pos B).le).trans_eq ?_
  · by_cases hf : f p = 0
    · simp [hf]
    exact mul_le_mul_of_nonneg_left (hp p hf) (sq_nonneg _)
  · simp only [mul_pow,←sum_mul,←mul_sum]
    ring

theorem variance {X : Type} [Fintype X] {f : X → ℝ} (hf : ∀ p, 0 ≤ f p) (v : X → ℝ) :
    (∑ p, f p * v p)^2 ≤ (∑ p, f p) * ∑ p, f p * v p^2 := by
  have he := sum_mul_sq_le_sq_mul_sq univ (fun p => √(f p)) (fun p => √(f p)*v p)
  simpa only [←mul_assoc,←sq,mul_pow,Real.sq_sqrt (hf _)] using he

theorem col_moment {w : Site B → ℝ} (hw : ∀ k, 0 ≤ w k)
    (ht : 0 ≤ t) (hf : ∀ p, 0 ≤ f p) (hs : ∑ p, f p = t^2)
    (hp : ∀ p, f p ≠ 0 → moment w (P p) ≤ a) :
    moment w (col (assign t f P)) ≤ t^6 * a := by
  have hm : ∑ p, t*f p = t^3 := by rw [←mul_sum,hs];ring
  have hv (k : Site B) : col (assign t f P) k ^ 2 ≤ t^3 * ∑ p, (t*f p)*P p k^2 := by
    rw [←hm]
    exact variance (fun p => mul_nonneg ht (hf p)) _
  have hs' : moment w (col (assign t f P)) ≤ t^3 * ∑ p, (t*f p)*moment w (P p) := by
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun k _ =>
      mul_le_mul_of_nonneg_left (hv k) (hw k)) (volume_pos B).le).trans_eq ?_
    simp only [moment,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun k _ => by ring
  refine hs'.trans ?_
  have hk (p : Site B) : (t*f p)*moment w (P p) ≤ (t*f p)*a := by
    by_cases he : f p = 0
    · simp [he]
    exact mul_le_mul_of_nonneg_left (hp p he) (mul_nonneg ht (hf p))
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => hk p) (by positivity : 0 ≤ t^3)).trans_eq ?_
  rw [←sum_mul,hm];ring

end Weave
end Moat
