module

public import Moat.Ket
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # A compactly supported quadratic spline window and its uniform Taylor error
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Window

def pos (x : ℝ) := max x 0
def ramp (x : ℝ) := pos x ^ 2

def bump (x : ℝ) :=
  (ramp (x+2) - 2*ramp (x+1) + 2*ramp (x-1) - ramp (x-2))/2

def tangent (x : ℝ) :=
  pos (x+2) - 2*pos (x+1) + 2*pos (x-1) - pos (x-2)

theorem ramp_error (x y : ℝ) :
    |ramp y - ramp x - 2 * pos x * (y-x)| ≤ (y-x)^2 := by
  unfold ramp pos
  rw [abs_le]
  rcases le_total x 0 with h|h
  · rw [max_eq_right h]
    rcases le_total y 0 with h'|h'
    · rw [max_eq_right h']; constructor <;> nlinarith
    · rw [max_eq_left h']; constructor <;> nlinarith
  · rw [max_eq_left h]
    rcases le_total y 0 with h'|h'
    · rw [max_eq_right h']; constructor <;> nlinarith
    · rw [max_eq_left h']; constructor <;> nlinarith

theorem bump_error (x y : ℝ) :
    |bump y - bump x - tangent x * (y-x)| ≤ 3*(y-x)^2 := by
  have h₁ := abs_le.mp (ramp_error (x+2) (y+2))
  have h₂ := abs_le.mp (ramp_error (x+1) (y+1))
  have h₃ := abs_le.mp (ramp_error (x-1) (y-1))
  have h₄ := abs_le.mp (ramp_error (x-2) (y-2))
  rw [abs_le]; unfold bump tangent; constructor <;> linarith

theorem shape (x : ℝ) :
    0 ≤ bump x ∧ bump x ≤ 1 ∧ |tangent x| ≤ 1 ∧
    (|x| ≤ 1 → 1/2 ≤ bump x) ∧ (2 ≤ |x| → bump x = 0) := by
  unfold bump tangent ramp pos
  rcases le_total x (-2) with h|h
  · rw [max_eq_right (show x+2 ≤ 0 by linarith),max_eq_right (show x+1 ≤ 0 by linarith),
      max_eq_right (show x-1 ≤ 0 by linarith),max_eq_right (show x-2 ≤ 0 by linarith)]
    simp only [abs_le,le_abs]
    refine ⟨by norm_num,by norm_num,by norm_num,fun h => by linarith,fun _ => by norm_num⟩
  rw [max_eq_left (show 0 ≤ x+2 by linarith)]
  rcases le_total x (-1) with h₁|h₁
  · rw [max_eq_right (show x+1 ≤ 0 by linarith),max_eq_right (show x-1 ≤ 0 by linarith),
      max_eq_right (show x-2 ≤ 0 by linarith)]
    simp only [abs_le,le_abs]; constructor
    · nlinarith
    refine ⟨by nlinarith,by constructor <;> linarith,fun h => by nlinarith,?_⟩
    rintro (h|h) <;> nlinarith
  rw [max_eq_left (show 0 ≤ x+1 by linarith)]
  rcases le_total x 1 with h₂|h₂
  · rw [max_eq_right (show x-1 ≤ 0 by linarith),max_eq_right (show x-2 ≤ 0 by linarith)]
    simp only [abs_le,le_abs]
    refine ⟨by nlinarith,by nlinarith [sq_nonneg x],by constructor <;> linarith,fun _ => by nlinarith,?_⟩
    rintro (h|h) <;> linarith
  rw [max_eq_left (show 0 ≤ x-1 by linarith)]
  rcases le_total x 2 with h₃|h₃
  · rw [max_eq_right (show x-2 ≤ 0 by linarith)]
    simp only [abs_le,le_abs]
    refine ⟨by nlinarith,by nlinarith,by constructor <;> linarith,fun h => by nlinarith,?_⟩
    rintro (h|h) <;> nlinarith
  rw [max_eq_left (show 0 ≤ x-2 by linarith)]
  simp only [abs_le]
  exact ⟨by linarith,by linarith,by constructor <;> linarith,fun h => by linarith,fun _ => by ring⟩

theorem bump_abs (x : ℝ) : |bump x| ≤ 1 := by
  rw [abs_of_nonneg (shape x).1]
  exact (shape x).2.1

theorem bump_lip (x y : ℝ) : |bump y-bump x| ≤ 4*|y-x| := by
  by_cases h : |y-x| ≤ 1
  · have he := bump_error x y
    have ht : |tangent x * (y-x)| ≤ |y-x| := by
      rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) (shape x).2.2.1
    have hh : (y-x)^2 ≤ |y-x| := by
      rw [←sq_abs]
      exact pow_le_of_le_one (abs_nonneg _) h (by decide)
    rw [abs_le] at he ht ⊢
    constructor <;> linarith
  · have ha := abs_le.mp (bump_abs x)
    have hb := abs_le.mp (bump_abs y)
    rw [abs_le];constructor <;> linarith

def psi (d c x : ℝ) := bump ((x-c)/d)
def jet (d c x : ℝ) := tangent ((x-c)/d) / d

theorem psi_abs (d c x : ℝ) : |psi d c x| ≤ 1 := bump_abs _

theorem psi_core {d c x : ℝ} (hd : 0 < d) (hc : |x-c| ≤ d) : 1/2 ≤ psi d c x :=
  (shape _).2.2.2.1 (by rw [abs_div,abs_of_pos hd,div_le_one hd]; exact hc)

theorem psi_active {d c x : ℝ} (hd : 0 < d) (h : psi d c x ≠ 0) : |x-c| < 2*d := by
  by_contra! he
  exact h ((shape _).2.2.2.2 (by rw [abs_div,abs_of_pos hd,le_div_iff₀ hd]; exact he))

theorem psi_lip {d : ℝ} (hd : 0 < d) (c x y : ℝ) :
    |psi d c x - psi d c y| ≤ 4*|x-y|/d := by
  have h := bump_lip ((y-c)/d) ((x-c)/d)
  rwa [←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hd,←mul_div_assoc] at h

theorem psi_error (d : ℝ) (c x y : ℝ) :
    |psi d c y - psi d c x - jet d c x * (y-x)| ≤ 3*(y-x)^2/d^2 := by
  have h := bump_error ((x-c)/d) ((y-c)/d)
  rw [←sub_div,sub_sub_sub_cancel_right,div_pow,←mul_div_assoc] at h
  unfold psi jet
  rw [div_mul_eq_mul_div,mul_div_assoc 3]
  exact h

end Window
end Moat
