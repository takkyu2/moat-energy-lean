module

public import Moat.VerbenaField
public import Moat.SkeinPhysical

/-! # Inverse transform of the three creation channel
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Verbena

open Moat.Twill
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z k p q : Site L} {a b d t B : ℝ} {n : ℕ}

variable {X : Type} [Fintype X] {H : Site L → X → ℂ}
    {F : Site L → Site L → Wave X} {V : Site L → Site L → Site L → Wave X}
    {T : Site L → Site L → Site L → Site L → Wave X} {r e : ℝ}


abbrev Four (L : ℕ) (E : Type) := Site L → Site L → Site L → Site L → E

def bulk (T : Four L E) (w : Index L) :=
  T (w.1-(w.2.1+w.2.2.1+w.2.2.2)) w.2.1 w.2.2.1 w.2.2.2

def fourSum (T : Four L E) := ∑ k, ∑ p, ∑ q, ∑ l, ‖T k p q l‖^2

theorem swap_sum {A : Type} [AddCommMonoid A] (B : Four L A) :
    (∑ k, ∑ p, ∑ q, ∑ l, B k p q l) = ∑ p, ∑ q, ∑ l, ∑ k, B k p q l := by
  rw [sum_comm]
  exact sum_congr rfl fun p _ => Skein.swap_sum (fun k => B k p)

omit [InnerProductSpace ℂ E] in
theorem bulk_price (T : Four L E) : (∑ w, ‖bulk T w‖^2) = fourSum T := by
  simp only [bulk,Fintype.sum_prod_type (α₁:=Site L),fourSum]
  rw [swap_sum]
  conv => rhs;rw [swap_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun l _ =>
    Equiv.sum_comp (Equiv.subRight (p+q+l)) (fun k => ‖T k p q l‖^2)

theorem shift (k p q l x y z b : Site L) :
    wave (k,p,q,l) (x,y-x,z-x,b-x) =
      plane (k-(p+q+l)) x * (plane p y * (plane q z * plane l b)) := by
  change plane k x * (plane p (y-x) * (plane q (z-x) * plane l (b-x))) = _
  have h := Skein.shift_two k p q x y z
  change plane k x * (plane p (y-x) * plane q (z-x)) = _ at h
  rw [←mul_assoc (plane p _),←mul_assoc,h,mul_right_comm,Skein.shift_one,sub_sub]
  ring

theorem render_three (T : Four L E) (x y z b : Site L) :
    render (bulk T) (x,y-x,z-x,b-x) =
      ∑ k, plane k x • ∑ p, plane p y • ∑ q, plane q z • ∑ l, plane l b • T k p q l := by
  simp only [render,bulk,Fintype.sum_prod_type (α₁:=Site L),shift,smul_sum,smul_smul]
  rw [swap_sum]
  conv => rhs;rw [swap_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun l _ =>
    Equiv.sum_comp (Equiv.subRight (p+q+l))
      (fun k => (plane k x * (plane p y * (plane q z * plane l b))) • T k p q l)

omit [Fintype X] in
theorem symmetric (h : ∀ k p q l, T k p q l = T k p l q) (x i j l : Site L) :
    render (bulk T) (x,i-x,j-x,l-x) = render (bulk T) (x,i-x,l-x,j-x) := by
  simp only [render_three,smul_sum,smul_smul]
  refine sum_congr rfl fun k _ => sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun u _ => ?_
  rw [h k p u q,mul_comm (plane u j)]

end Verbena
end Moat
