module

public import Moat.QuartetTrial

/-! # Permutation invariance of the three independent Fourier sums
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
abbrev Array4 (L : ℕ) (R : Type) := Site L → Site L → Site L → Site L → R

variable {A B F G : Array4 L ℝ} {V W : Array4 L ℂ}
variable {R : Type} [AddCommMonoid R]

def rest (Q l p q : Site L) := Q-p-q-l

def scan (Q : Site L) (F : Array4 L R) := ∑ q, ∑ p, ∑ l, F (rest Q l p q) l p q

section
variable {S : Type}
def ab (F : Array4 L S) : Array4 L S := fun k l p q => F l k p q
def bc (F : Array4 L S) : Array4 L S := fun k l p q => F k p l q
def cd (F : Array4 L S) : Array4 L S := fun k l p q => F k l q p
def Symm (F : Array4 L S) := ab F = F ∧ bc F = F ∧ cd F = F
end

omit [NeZero L] in
theorem total (Q l p q : Site L) : rest Q l p q+l+p+q = Q := by
  unfold rest;abel

omit [NeZero L] in
theorem rest_swap (Q l p q : Site L) : rest Q (rest Q l p q) p q = l := by
  unfold rest;abel

theorem scan_ab (Q : Site L) (F : Array4 L R) : scan Q (ab F) = scan Q F := by
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ =>
    Fintype.sum_equiv (Equiv.subLeft (Q-p-q)) _ _ fun l => ?_
  change F l (rest Q l p q) p q = F (rest Q (rest Q l p q) p q) (rest Q l p q) p q
  rw [rest_swap]

theorem scan_bc (Q : Site L) (F : Array4 L R) : scan Q (bc F) = scan Q F := by
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun l _ => ?_
  change F (rest Q p l q) l p q = F (rest Q l p q) l p q
  rw [show rest Q p l q = rest Q l p q by unfold rest;abel]

theorem scan_cd (Q : Site L) (F : Array4 L R) : scan Q (cd F) = scan Q F := by
  rw [scan,scan,sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => sum_congr rfl fun l _ => by
    change F (rest Q l q p) l p q = _
    rw [show rest Q l q p = rest Q l p q by unfold rest;abel]

theorem scan_add (Q : Site L) (F G : Array4 L R) : scan Q (F+G) = scan Q F + scan Q G := by
  simp only [scan,Pi.add_apply,sum_add_distrib]

theorem scan_mul (Q : Site L) (b : ℝ) (F : Array4 L ℝ) :
    scan Q (fun k l p q => b * F k l p q) = b * scan Q F := by
  simp only [scan,←mul_sum]

theorem scan_le {F G : Array4 L ℝ}
    (h : ∀ k l p q, k+l+p+q = Q → F k l p q ≤ G k l p q) : scan Q F ≤ scan Q G :=
  sum_le_sum fun q _ => sum_le_sum fun p _ => sum_le_sum fun l _ =>
    h _ _ _ _ (total Q l p q)

end FourLeg
end Moat
