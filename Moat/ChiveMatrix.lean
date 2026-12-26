module

public import Moat.SkeinAlgebra

/-! # Quadratic bounds for Hilbert-space-valued inputs to a momentum fiber
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Chive
variable {X Y I J E : Type} [Fintype Y] [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {B D d : ℝ} {n : ℕ} {A C : Y → I → ℂ}
set_option maxHeartbeats 750000

def Bound (A : Y → I → ℂ) (B : ℝ) :=
  0 ≤ B ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : I → E),
    (∑ y, ‖∑ i, A y i • v i‖^2) ≤ B * ∑ i, ‖v i‖^2

theorem Bound.mono (h : Bound A B) (h' : B ≤ D) : Bound A D :=
  ⟨h.1.trans h',fun E _ _ v => (h.2 E v).trans
    (mul_le_mul_of_nonneg_right h' (sum_nonneg fun _ _ => sq_nonneg _))⟩

theorem trace (h : ∑ y, ∑ i, ‖A y i‖^2 ≤ B) : Bound A B := by
  refine ⟨(sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans h,?_⟩
  intro E _ _ v
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun y _ => Skein.dot (A y) v

theorem Bound.add (h : Bound A B) (g : Bound C D) :
    Bound (fun y i => A y i+C y i) (2*B+2*D) := by
  have := h.1
  have := g.1
  refine ⟨by positivity,?_⟩
  intro E _ _ u
  rw [add_mul,mul_assoc,mul_assoc (2:ℝ) D]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (h.2 E u) zero_le_two)
    (mul_le_mul_of_nonneg_left (g.2 E u) zero_le_two))
  simp only [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  simp only [add_smul,sum_add_distrib]
  exact Skein.add_le ..

theorem Bound.tint (h : Bound A B) {f : Y → ℂ} (hf : ∀ y, ‖f y‖ ≤ 1) :
    Bound (fun y i => f y*A y i) B := by
  refine ⟨h.1,?_⟩
  intro E _ _ u
  refine le_trans (sum_le_sum fun y _ => ?_) (h.2 E u)
  rw [←show f y • (∑ i, A y i • u i) = ∑ i, (f y*A y i) • u i by
    simp only [smul_sum,smul_smul],norm_smul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hf y)) _

theorem Bound.permute (h : Bound A B) (e : Y ≃ Y) : Bound (fun y => A (e y)) B := by
  refine ⟨h.1,?_⟩
  intro E _ _ u
  refine le_trans (le_of_eq ?_) (h.2 E u)
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem Bound.append (h : Bound A B) {P : Y → J → ℂ} (g : Bound P B) :
    Bound (fun y => Sum.elim (A y) (P y)) (2*B) := by
  refine ⟨mul_nonneg zero_le_two h.1,?_⟩
  intro E _ _ u
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rw [mul_add,mul_assoc,mul_assoc (2:ℝ)]
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (h.2 E (fun i => u (.inl i))) zero_le_two)
    (mul_le_mul_of_nonneg_left (g.2 E (fun j => u (.inr j))) zero_le_two))
  rw [mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun _ _ => Skein.add_le ..

end Chive
end Moat
