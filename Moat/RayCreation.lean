module

public import Moat.RayGram
public import Moat.RayEstimate

/-! # Simultaneous bound for the commutator and normal terms of the first kinetic channel
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ray
open Moat.Spectral Moat.Dual Moat.Mirror
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {r a b c d t s : ℝ} {ψ : Wave (Site L)} {f g h p q : Site L → ℝ}
    {T U : Mirror.Test I L}

variable {H : J → Site L → ℝ} {A : J → Mirror.Test I L}


variable {μ : Site L → ℝ}

def create (r : ℝ) (f : Site L → ℝ) (H : J → Site L → ℝ) (A : J → Mirror.Test I L)
    (ψ : Wave (Site L)) (t k : Site L) :=
  ∑ x, raise (freeMode I r (packet f x)) (input r H A ψ t k x)

def loadSq (r : ℝ) (H : J → Site L → ℝ) (A : J → Mirror.Test I L) (ψ : Wave (Site L)) :=
  ∑ k, ∑ x, ‖blend r H A ψ k x‖^2

def normalPrice (μ : Site L → ℝ) (H : J → Site L → ℝ) :=
  ∑ i, ∑ j, √(area μ) * √(area (product (H i) (H j)))

def budget (r b : ℝ) (μ f : Site L → ℝ) (H : J → Site L → ℝ) (A : J → Mirror.Test I L)
    (ψ : Wave (Site L)) :=
  r/volume L * loadSq r H A ψ + normalPrice μ H * (b^2 * Spectral.mass ψ f)

omit [Nonempty I] in
theorem per_mode (hr : 1 < r) (hf : ∀ q, |f q| ≤ 1) (H : J → Site L → ℝ)
    (A : J → Mirror.Test I L) (ψ : Wave (Site L)) (t k : Site L) :
    ‖create r f H A ψ t k‖^2 ≤
      r/volume L * (∑ x, ‖blend r H A ψ (k+t) x‖^2) + extra r f H A ψ t k := by
  rw [create,Dual.create]
  refine add_le_add ((gram_le hr hf (input r H A ψ t k)).trans_eq ?_) le_rfl
  simp only [input,norm_smul,mul_pow,Complex.norm_conj,plane_norm,←mul_sum,volume]
  ring

omit [Nonempty I] in
theorem fixed_shift (hr : 1 < r) (hf : ∀ q, |f q| ≤ 1)
    (H : J → Site L → ℝ) (A : J → Mirror.Test I L) (ψ : Wave (Site L)) (t : Site L) :
    ∑ k, ‖create r f H A ψ t k‖^2 ≤
      r/volume L * loadSq r H A ψ + ∑ k, extra r f H A ψ t k := by
  refine (sum_le_sum (s:=univ) fun k _ => per_mode hr hf H A ψ t k).trans_eq ?_
  rw [sum_add_distrib,←mul_sum,loadSq]
  exact congrArg (fun u => r/volume L * u + _) (Equiv.sum_comp (Equiv.addRight t)
    (fun k => ∑ x, ‖blend r H A ψ k x‖^2))

theorem averaged (hr : 1 < r) (hf : ∀ q, |f q| ≤ 1)
    (ht : ∀ i x, idle r (A i x)) (hb : ∀ i x w, ‖A i x w‖ ≤ b * ‖w‖)
    (hp : ∀ t, 0 ≤ μ t) (hm : ∑ t, μ t = 1)
    (H : J → Site L → ℝ) (ψ : Wave (Site L)) :
    ∑ t, μ t * ∑ k, ‖create r f H A ψ t k‖^2 ≤ budget r b μ f H A ψ := by
  refine (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (fixed_shift hr hf H A ψ t) (hp t)).trans ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,hm,one_mul,budget]
  refine add_le_add le_rfl ?_
  simpa only [normalPrice,sum_mul] using normal_sum hr ht hb μ f H ψ

end Ray
end Moat
