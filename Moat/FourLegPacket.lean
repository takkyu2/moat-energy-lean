module

public import Moat.FourLegPhase
public import Moat.FourLegExchange

/-! # The two translation modes of the four-particle trial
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
def packet (Q : Site L) (t : ℝ) (A B : Array4 L ℝ) (x y z u : Site L) :=
  mix t (wave (Q+Q) A x y z u) (wave 0 B x y z u)

theorem packet_sym (ha : Symm A) (hb : Symm B) (Q : Site L) (t : ℝ) :
    Quartet.symmetric (packet Q t A B) := by
  have hu := wave_sym ha (Q+Q)
  have hv := wave_sym hb 0
  apply Symm.realize
  refine ⟨?_,?_,?_⟩ <;> funext x y z u
  · change mix t (ab (wave (Q+Q) A) x y z u) (ab (wave 0 B) x y z u) = _
    rw [hu.1,hv.1];rfl
  · change mix t (bc (wave (Q+Q) A) x y z u) (bc (wave 0 B) x y z u) = _
    rw [hu.2.1,hv.2.1];rfl
  · change mix t (cd (wave (Q+Q) A) x y z u) (cd (wave 0 B) x y z u) = _
    rw [hu.2.2,hv.2.2];rfl

theorem packet_eq (Q : Site L) (t : ℝ) (A B : Array4 L ℝ) (x : Site L) :
    packet Q t A B x =
      paint (fun l p q => mix t (atom (Q+Q) A x l p q) (atom 0 B x l p q)) := by
  funext y z u
  simp only [packet,wave,paint,Duet.canvas,Duet.spread,mix,mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem packet_move (Q : Site L) (t : ℝ) (A B : Array4 L ℝ) :
    stencil (packet Q t A B) = packet Q t (push A) (push B) := by
  funext x y z u
  change _ = mix t (wave (Q+Q) (push A) x y z u) (wave 0 (push B) x y z u)
  rw [←wave_move,←wave_move]
  simp only [stencil,packet,mix,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

end FourLeg
end Moat
