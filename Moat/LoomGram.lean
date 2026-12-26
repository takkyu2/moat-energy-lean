module

public import Moat.LoomShell

/-! # Schur bound for signed rows with arbitrary translated output distributions
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Loom
open PairLog
variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {i j : X} {p : Y} {δ B C D t a b c r s u : ℝ} {h f : X → ℝ} {j₀ : ℕ}
variable {K : X → Y → ℝ}

structure Law (h : X → ℝ) (C : ℝ) (K : X → Y → ℝ) : Prop where
  pos : 0 ≤ C
  nonneg : ∀ i p, 0 ≤ K i p
  mass : ∀ i, ∑ p, K i p ≤ 1
  cap : ∀ i p, K i p ≤ C / h i^2

def gram (K : X → Y → ℝ) (i j : X) := ∑ p, K i p * K j p
def transfer (K : X → Y → ℝ) (f : X → ℝ) (p : Y) := ∑ i, f i*K i p

variable (k : Law h C K)
include k

omit [Fintype X] in
theorem Law.gram_left (i j : X) : gram K i j ≤ C / h i^2 := by
  have hc := k.pos
  refine (sum_le_sum (s:=univ) fun p _ => mul_le_mul_of_nonneg_right
    (k.cap i p) (k.nonneg j p)).trans ?_
  rw [←mul_sum]
  exact mul_le_of_le_one_right (by positivity) (k.mass _)

omit [Fintype X] in
theorem Law.gram_right (i j : X) : gram K i j ≤ C / h j^2 := by
  rw [show gram K i j = gram K j i by unfold gram; simp_rw [mul_comm]]
  exact k.gram_left j i

variable (g : Growth h D)
include g

theorem Law.schur (i : X) :
    ∑ j, (1/h j^3)*gram K i j ≤ 80*C*D / h i := by
  have hc := k.pos
  have ht := g.positive i
  rw [←sum_sdiff (subset_univ (disk h (h i)))]
  refine le_trans (b:=C*(64*D/h i) + (16*D*h i)*(C/h i^2)) (add_le_add ?_ ?_)
    (le_of_eq (by field_simp;ring))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (g.outer ht) hc)
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    exact (mul_le_mul_of_nonneg_left (k.gram_right i j)
      (by have := g.positive j; positivity : 0 ≤ 1/h j^3)).trans_eq (by ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (g.inner ht)
    (by positivity : 0 ≤ C/h i^2))
  rw [sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (k.gram_left i j) (by have := g.positive j;positivity)

theorem Law.point (f : X → ℝ) (p : Y) :
    (transfer K f p)^2 ≤ (∑ i, f i^2*h i^3*K i p) * ∑ j, (1/h j^3)*K j p := by
  let b (i : X) := √((1/h i^3)*K i p)
  have hb (i : X) : b i ^ 2 = (1/h i^3)*K i p :=
    sq_sqrt (mul_nonneg (one_div_nonneg.mpr (pow_nonneg (g.positive i).le _)) (k.nonneg ..))
  have he (i : X) : f i*h i^3*b i*b i = f i*K i p := by
    have hi := g.positive i
    rw [mul_assoc,←sq,hb]
    field_simp
  have hd (i : X) : (f i*h i^3*b i)^2 = f i^2*h i^3*K i p := by
    have hi := g.positive i
    rw [mul_pow,hb]
    field_simp
  have hh : ∑ i, f i*h i^3*b i*b i = transfer K f p := sum_congr rfl fun i _ => he i
  have hl : ∑ i, (f i*h i^3*b i)^2 = ∑ i, f i^2*h i^3*K i p := sum_congr rfl fun i _ => hd i
  rw [←hh,←hl,show ∑ j, 1/h j^3*K j p = ∑ j, b j^2 from
    sum_congr rfl fun j _ => (hb j).symm]
  exact sum_mul_sq_le_sq_mul_sq univ (fun i => f i*h i^3*b i) b

theorem Law.bound (f : X → ℝ) :
    ∑ p, (transfer K f p)^2 ≤ 80*C*D * ∑ i, f i^2*h i^2 := by
  refine (sum_le_sum (s:=univ) fun p _ => k.point g f p).trans ?_
  simp only [sum_mul]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hh := mul_le_mul_of_nonneg_left (k.schur g i)
    (show 0 ≤ f i^2*h i^3 by have := g.positive i; positivity)
  refine le_trans (le_trans (le_of_eq ?_) hh) (le_of_eq ?_)
  · simp only [gram,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => by ring
  have hi := g.positive i
  field_simp

end Loom
end Moat
