module

public import Moat.FourLegPacket
public import Moat.FourLegMoments

/-! # Local Parseval identities for occupation, kinetic energy and second differences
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
def flat (L : ℕ) (_ : Site L) : ℝ := 1
def kin (p : Site L) := Duet.band p^2
def bend (p : Site L) := Duet.band p^4

def price (Q : Site L) (t : ℝ) (f : Site L → ℝ) (A B : Array4 L ℝ) :=
  t^2/4 * (moment (Q+Q) f A + moment 0 f B)

theorem level (h : Duet.Axis Q) (t : ℝ) (A B : Array4 L ℝ) (x : Site L) :
    cube (packet Q t A B x) = price Q t (flat L) A B := by
  rw [packet_eq,paint_cube]
  simp only [atom,mix_rest h,price,moment,scan,flat,one_mul,←mul_sum,sum_add_distrib]
  ring

theorem price_push (Q : Site L) (t : ℝ) (f : Site L → ℝ) (A B : Array4 L ℝ) :
    price Q t f (push A) (push B) = price Q t (fun k => f k * Duet.band k^2) A B := by
  simp only [price,moment,push,mul_pow,mul_assoc]

theorem motion (h : Duet.Axis Q) (t : ℝ) (A B : Array4 L ℝ) (x : Site L) :
    cube (stencil (packet Q t A B) x) = price Q t kin A B := by
  rw [packet_move,level h,price_push]
  simp only [flat,one_mul]
  rfl

theorem second (h : Duet.Axis Q) (t : ℝ) (A B : Array4 L ℝ) (x : Site L) :
    cube (stencil (stencil (packet Q t A B)) x) = price Q t bend A B := by
  rw [packet_move,motion h,price_push]
  exact congrArg (fun f => price Q t f A B) (funext fun k => by unfold kin bend;ring)

end FourLeg
end Moat
