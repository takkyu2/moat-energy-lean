module

public import Moat.LinenTransform
public import Moat.GinkgoMove

/-! # The shift kernel for coupling a low leg to a chosen displacement
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Linen
open Moat.Chords Moat.Spectral Moat.Pane Moat.Axial
variable {L : ℕ} [NeZero L] {x y z k m l v u q t : Site L} {r a d : ℝ}
    {Z W : Finset (Site L)}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "𝑲" => Site L
local notation "𝑱" => Axial.Label L
set_option maxHeartbeats 900000

open Moat.Mirror
variable {I J M : Type} [Fintype I] [Fintype J] [Fintype M]
    {i : I} {f g μ : Site L → ℝ} {P : J → Site L → ℝ}
local notation "𝑿" => Wave (Space I (Site L))

def shift (μ : 𝑲 → ℝ) (P : J → 𝑲 → ℝ) (j : J) (q : 𝑲) :=
  ∑ v, μ (q-v)*P j v

def take (f : 𝑲 → ℝ) (P : J → 𝑲 → ℝ) (v : 𝑲) (j : J) (l : 𝑲) :=
  f l*P j (l+v)

omit [Fintype J] in
theorem shifted (μ : 𝑲 → ℝ) (P : J → 𝑲 → ℝ) (j : J) (l q : 𝑲) :
    shift μ P j (l+q) = ∑ v, μ (q-v)*P j (l+v) := by
  symm
  exact Fintype.sum_equiv (Equiv.addLeft l) _ _ fun v => by
    change μ (q-v)*P j (l+v) = μ (l+q-(l+v))*P j (l+v)
    rw [add_sub_add_left_eq_sub]

theorem partition (h : ∑ x, μ x = 1) (q : 𝑲) : ∑ v, μ (q-v) = 1 :=
  (Equiv.sum_comp (Equiv.subLeft q) μ).trans h

theorem total (hh : ∀ x, 0 ≤ μ x) (h : ∑ x, μ x = 1)
    (hP : ∀ x, (∑ j, (P j x)^2) ≤ 1) (q : 𝑲) :
    ∑ j, (shift μ P j q)^2 ≤ 1 := by
  have h₁ (j : J) : (shift μ P j q)^2 ≤ ∑ v, μ (q-v)*P j v ^ 2 := by
    have h₂ := sum_mul_sq_le_sq_mul_sq univ (fun v => √(μ (q-v)))
      (fun v => √(μ (q-v))*P j v)
    simp only [←mul_assoc,←sq,sq_sqrt (hh _),mul_pow,partition h,one_mul] at h₂
    exact h₂
  refine (sum_le_sum (s:=univ) fun j _ => h₁ j).trans ?_
  rw [sum_comm,←partition h q]
  exact sum_le_sum fun v _ => by
    rw [←mul_sum]
    exact mul_le_of_le_one_right (hh _) (hP _)

def combine (μ : 𝑲 → ℝ) (P : J → 𝑲 → ℝ) (U : 𝑲 → J → E) (q K : 𝑲) :=
  ∑ j, (shift μ P j q:ℂ) • fourier (fun x => U x j) K

def output (μ : 𝑲 → ℝ) (P : J → 𝑲 → ℝ) (b : 𝑲 → 𝑲 → M → ℂ)
    (U : 𝑲 → M → J → E) (k u p : 𝑲) :=
  ∑ m, b k u m • combine μ P (fun x => U x m) (p+u) (k+u+p)

end Linen
end Moat
