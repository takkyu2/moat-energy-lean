module

public import Moat.FourLegWeighted

/-! # A uniform bound for symmetrizations with overlapping supports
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
theorem six_sq {a b c d e f : ℝ} :
    (a+b+c+d+e+f)^2 ≤ 6*(a^2+b^2+c^2+d^2+e^2+f^2) := by
  have h (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    linarith only [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  linarith only [h a b c,h d e f,sq_nonneg (a+b+c-(d+e+f))]

omit [NeZero L] in
theorem six_bound (A : Array4 L ℝ) (k l p q : Site L) :
    six A k l p q ^ 2 ≤ 6*six (sqr A) k l p q := by
  rw [six_apply,six_apply]; exact six_sq

omit [NeZero L] in
theorem pair_bound (A : Array4 L ℝ) (k l p q : Site L) :
    pair (six A) k l p q ^ 2 ≤ 12*pair (six (sqr A)) k l p q := by
  rw [pair_apply,pair_apply]
  linarith only [six_bound A k l p q,six_bound A l k p q,
    sq_nonneg (six A k l p q-six A l k p q)]

omit [NeZero L] in
theorem sym_bound (A : Array4 L ℝ) (k l p q : Site L) :
    sqr (sym A) k l p q ≤ 24*sym (sqr A) k l p q := by
  rw [sqr];simp only [sym,ends,cd,Pi.add_apply]
  linarith only [pair_bound A k l p q,pair_bound A k l q p,
    sq_nonneg (pair (six A) k l p q-pair (six A) k l q p)]

theorem rough (Q : Site L) (A : Array4 L ℝ) (hf : ∀ p, 0 ≤ f p) :
    moment Q f (sym A) ≤ 144 * debt Q f A := by
  have hv := volume_pos L
  have he : scan Q (mul (legs f) (sqr (sym A))) ≤
      scan Q (fun k l p q => 24 * mul (legs f) (sym (sqr A)) k l p q) := by
    apply scan_le
    intro k l p q _
    simp only [mul]
    rw [mul_left_comm (24:ℝ)]
    exact mul_le_mul_of_nonneg_left (sym_bound ..)
      (add_nonneg (add_nonneg (add_nonneg (hf _) (hf _)) (hf _)) (hf _))
  rw [scan_mul,sum_sym] at he
  have hh := average (symm A) Q f
  change 𝑽^3*scan Q (mul (legs f) (sqr (sym A))) = _ at hh
  change _ ≤ 144*(𝑽^3*scan Q (mul (legs f) (sqr A)))
  linarith only [hh,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 𝑽^3)]

end FourLeg
end Moat
