module

public import Moat.TrayScalar

/-! # An inverse bound using the exact two-point divided difference
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tray

open Moat.Skein Moat.Chords
variable {L : ℕ} [NeZero L] {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    {x y z u : Index L} {n : ℕ} {a b d t B C D σ : ℝ}
    {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    {A : Index L → E} {R : Index L → F} {P : E → Prop} {Q : F → Prop}
local notation "𝑉" => volume L

def allowance (B : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => allowance B n + 4^n*(4^n*(B*allowance B n)*allowance B n)

theorem allowance_pos (hb : 0 ≤ B) (n : ℕ) : 0 < allowance B n := by
  induction n with
  | zero => rw [allowance];norm_num
  | succ n ih => rw [allowance];positivity

theorem At.inverse {f : Index L → ℝ} (ha : 0 < a) (hb : 0 ≤ B)
    (h : At d (Sq (B*a^2)) n f x) (hl : ∀ y, Reach n x y → a ≤ f y) :
    At d (Sq (allowance B n/a^2)) n (fun y => (f y)⁻¹) x := by
  induction n generalizing x with
  | zero =>
    rw [At,allowance,Sq,inv_pow,one_div]
    exact (inv_le_inv₀ (pow_pos (ha.trans_le (hl x (here ..))) 2) (pow_pos ha 2)).2
      (pow_le_pow_left₀ ha.le (hl x (here ..)) 2)
  | succ n ih =>
    have hp := allowance_pos hb n
    have h₁ := ih h.drop (fun y hy => hl _ (.inl hy))
    have hh : allowance B n/a^2 ≤ allowance B (n+1)/a^2 := by
      rw [allowance]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
    refine ⟨h₁.sq_up hh,fun u hu => ?_⟩
    have h₂ := ih (h.walk hu) (fun y hy => hl _ (.inr ⟨u,hu,hy⟩))
    refine ⟨h₂.sq_up hh,?_⟩
    have he := (((h.diff hu).times h₁).times h₂.slide).scale (-1)
    refine (he.sq_up ?_).congr ?_
    · rw [allowance]
      apply le_trans _ (div_le_div_of_nonneg_right (le_add_of_nonneg_left hp.le) (sq_nonneg a))
      exact le_of_eq (by field_simp)
    intro y hy
    have hf := (ha.trans_le (hl y (.inl hy))).ne'
    have hg := (ha.trans_le (hl (y-u) (.inr ⟨u,hu,hy.move u⟩))).ne'
    simp only [shift,smul_eq_mul]
    field_simp
    ring

end Tray
end Moat
