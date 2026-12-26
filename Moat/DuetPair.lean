module

public import Moat.DuetTransform

/-! # Symmetric zero-total-momentum pair, diagonal and moments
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

def push (f : Site B → ℝ) (p : Site B) := band p * f p

def first (f : Site B → ℝ) := volume B * ∑ p, f p^2

def strip (f : Site B → ℝ) (x p : Site B) := -(f p:ℂ) * phase (-p) x

def two (f : Site B → ℝ) (x : Site B) := spread (strip f x)

theorem two_sym (hf : ∀ p, f (-p) = f p) : Sym (two f) := by
  intro x y
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun p => ?_
  simp only [strip,Equiv.neg_apply,neg_neg,hf]
  ring

theorem two_diag (hf : ∑ p, f p = t^2) (x : Site B) :
    two f x x = -(t:ℂ)^2 := by
  have he (p : Site B) : phase p x * strip f x p = -(f p:ℂ) := by
    unfold strip
    rw [neg_left,mul_left_comm,unit,mul_one]
  rw [two,spread]
  simp_rw [he]
  rw [sum_neg_distrib,←Complex.ofReal_sum,hf,Complex.ofReal_pow]

theorem two_weight (f : Site B → ℝ) (x : Site B) : weight (two f x) = first f := by
  rw [two,mass]
  simp [strip,first]

theorem two_stencil (f : Site B → ℝ) : stencil (two f) = two (push f) := by
  funext x y
  unfold two
  rw [spread_stencil]
  congr 1
  funext p
  change stencil (fun z => -(f p:ℂ)*phase (-p) z) x = _
  rw [pure,reflect,strip,push,Complex.ofReal_mul]
  ring

end Duet
end Moat
