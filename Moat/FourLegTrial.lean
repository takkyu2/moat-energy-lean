module

public import Moat.FourLegPrices
public import Moat.FourLegReflect

/-! # Reflection completes both possible total momenta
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
def odd (A : Array4 L ℝ) := sym A - mir A
def even (B : Array4 L ℝ) := sym B + mir B
def trial (Q : Site L) (t : ℝ) (A B : Array4 L ℝ) := packet Q t (odd A) (even B)

theorem symmetric (Q : Site L) (t : ℝ) (A B : Array4 L ℝ) :
    Quartet.symmetric (trial Q t A B) := by
  unfold trial odd even mir
  rw [reflect_sym,reflect_sym]
  exact packet_sym ((symm _).sub (symm _)) ((symm _).add (symm _)) Q t

theorem local_cost (h : Duet.Axis Q) (t : ℝ) (A B : Array4 L ℝ) (x : Site L) :
    cube (trial Q t A B x) = price Q t (flat L) (odd A) (even B) ∧
    cube (stencil (trial Q t A B) x) = price Q t kin (odd A) (even B) ∧
    cube (stencil (stencil (trial Q t A B)) x) = price Q t bend (odd A) (even B) :=
  ⟨level h ..,motion h ..,second h ..⟩

omit [NeZero L] in
theorem flat_pos (p : Site L) : 0 ≤ flat L p := zero_le_one
omit [NeZero L] in
theorem kin_pos (p : Site L) : 0 ≤ kin p := sq_nonneg _
omit [NeZero L] in
theorem bend_pos (p : Site L) : 0 ≤ bend p := by unfold bend;positivity

omit [NeZero L] in
theorem flat_neg (k : Site L) : flat L (-k) = flat L k := rfl
theorem kin_neg (k : Site L) : kin (-k) = kin k := by rw [kin,kin,Duet.reflect]
theorem bend_neg (k : Site L) : bend (-k) = bend k := by rw [bend,bend,Duet.reflect]

end FourLeg
end Moat
