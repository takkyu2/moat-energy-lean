module

public import Moat.SkeinShift

/-! # Unitary padding of the single creation channel and change to total momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Skein

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

variable {X : Type} [Fintype X] {H : Site L → X → ℂ}
    {F : Site L → Site L → Wave X} {V : Site L → Site L → Site L → Wave X}
    {r e : ℝ} {S : Finset (Site L)}

def pad (F : Site L → Site L → E) (w : Index L) :=
  conj (plane w.2.2 0) • F (w.1-w.2.1) w.2.1

def bulk (V : Site L → Site L → Site L → E) (w : Index L) :=
  V (w.1-(w.2.1+w.2.2)) w.2.1 w.2.2

def singleSum (F : Site L → Site L → E) := ∑ k, ∑ p, ‖F k p‖^2
def tripleSum (V : Site L → Site L → Site L → E) := ∑ k, ∑ p, ∑ q, ‖V k p q‖^2

theorem unit_sum (L : ℕ) [NeZero L] :
    (∑ q : Site L, ‖conj (plane q 0)‖^2) = 1 := by
  have hl : (L:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  simp only [Complex.norm_conj,plane_norm,sum_const,card_univ,card_site,
    nsmul_eq_mul,Nat.cast_pow,inv_pow]
  exact mul_inv_cancel₀ (by positivity)

theorem pad_price (F : Site L → Site L → E) :
    (∑ w, ‖pad F w‖^2) = singleSum F := by
  simp only [pad,Fintype.sum_prod_type (α₁:=Site L),norm_smul,mul_pow,←sum_mul,unit_sum,one_mul,singleSum]
  rw [sum_comm]
  conv => rhs;rw [sum_comm]
  exact sum_congr rfl fun p _ => Equiv.sum_comp (Equiv.subRight p) (fun k => ‖F k p‖^2)

theorem swap_sum {A : Type} [AddCommMonoid A] (B : Site L → Site L → Site L → A) :
    (∑ k, ∑ p, ∑ q, B k p q) = ∑ p, ∑ q, ∑ k, B k p q := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem bulk_price (V : Site L → Site L → Site L → E) :
    (∑ w, ‖bulk V w‖^2) = tripleSum V := by
  simp only [bulk,Fintype.sum_prod_type (α₁:=Site L),tripleSum]
  rw [swap_sum]
  conv => rhs;rw [swap_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    Equiv.sum_comp (Equiv.subRight (p+q)) (fun k => ‖V k p q‖^2)

theorem shift_one (k p x y : Site L) :
    plane k x * plane p (y-x) = plane (k-p) x * plane p y := by
  rw [show plane k x = phase p x * plane (k-p) x by
    rw [←plane_move,sub_add_cancel]]
  rw [mul_assoc,mul_left_comm,show phase p x * plane p (y-x) = plane p y by
    rw [plane,←mul_div_assoc,←phase_add,add_sub_cancel,plane]]

theorem shift_two (k p q x y z : Site L) :
    wave (k,p,q) (x,y-x,z-x) = plane (k-(p+q)) x * (plane p y * plane q z) := by
  change plane k x * (plane p (y-x) * plane q (z-x)) = _
  rw [←mul_assoc,shift_one,mul_right_comm,shift_one,sub_sub,mul_assoc,
    mul_comm (plane q z) (plane p y)]

end Skein
end Moat
