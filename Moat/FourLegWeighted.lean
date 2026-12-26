module

public import Moat.FourLegShuffle
public import Moat.FourLegMoments

/-! # Symmetric weights on the permutation sum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace FourLeg
open Graft
variable {L : ℕ} [NeZero L] {Q P k l p q x y z u : Site L}
    {t a b c d ε : ℝ} {T U : Duet.Kernel L} {f : Site L → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
variable {A B F G : Array4 L ℝ} {V W : Array4 L ℂ}
variable {R : Type} [AddCommMonoid R]
def mul (A B : Array4 L ℝ) : Array4 L ℝ := fun k l p q => A k l p q * B k l p q
def sqr (A : Array4 L ℝ) : Array4 L ℝ := fun k l p q => A k l p q ^ 2

omit [NeZero L] in
theorem mul_add4 (F A B : Array4 L ℝ) : mul F (A+B) = mul F A + mul F B := by
  funext k l p q
  exact mul_add ..

omit [NeZero L] in
theorem mul_ab (h : Symm F) (A : Array4 L ℝ) : mul F (ab A) = ab (mul F A) := by
  change _ = mul (ab F) (ab A)
  rw [h.1]

omit [NeZero L] in
theorem mul_bc (h : Symm F) (A : Array4 L ℝ) : mul F (bc A) = bc (mul F A) := by
  change _ = mul (bc F) (bc A)
  rw [h.2.1]

omit [NeZero L] in
theorem mul_cd (h : Symm F) (A : Array4 L ℝ) : mul F (cd A) = cd (mul F A) := by
  change _ = mul (cd F) (cd A)
  rw [h.2.2]

omit [NeZero L] in
theorem mul_sym (h : Symm F) (A : Array4 L ℝ) : mul F (sym A) = sym (mul F A) := by
  simp only [sym,ends,pair,six,back,both,ac,bd,across,along,mul_add4,mul_ab h,mul_bc h,mul_cd h]

theorem sum_sym (Q : Site L) (f : Site L → ℝ) (A : Array4 L ℝ) :
    scan Q (mul (legs f) (sym (sqr A))) = 24 * scan Q (mul (legs f) (sqr A)) := by
  rw [mul_sym (legs_sym f),scan_sym]

theorem moment_of_sym (Q : Site L) (f : Site L → ℝ) (h : sqr (sym A) = sym (sqr A)) :
    moment Q f (sym A) = 6 * debt Q f A := by
  have hh := average (symm A) Q f
  change 𝑽^3*scan Q (mul (legs f) (sqr (sym A))) = _ at hh
  rw [h,sum_sym] at hh
  change _ = 6*(𝑽^3*scan Q (mul (legs f) (sqr A)))
  linarith only [hh]

end FourLeg
end Moat
