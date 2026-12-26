module

public import Moat.FourLegPhase

/-! # The two-particle Parseval identity for a contracted pair of modes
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
def duet (Q : Site L) (t : ℝ) (T U : Duet.Kernel L) (x y z : Site L) :=
  mix t (Duet.wing (Q+Q) T x y z) (Duet.wing 0 U x y z)

theorem duet_eq (Q : Site L) (t : ℝ) (T U : Duet.Kernel L) (x : Site L) :
    duet Q t T U x = Duet.canvas (fun p q =>
      mix t (Duet.amplitude (Q+Q) T x p q) (Duet.amplitude 0 U x p q)) := by
  funext y z
  simp only [duet,Duet.wing,Duet.canvas,Duet.spread,mix,mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem duet_square (h : Duet.Axis Q) (t : ℝ) (T U : Duet.Kernel L) (x : Site L) :
    square (duet Q t T U x) = t^2/4 * (Duet.second T + Duet.second U) := by
  have he (p q : Site L) :
      ‖mix t (Duet.amplitude (Q+Q) T x p q) (Duet.amplitude 0 U x p q)‖^2 =
        t^2/4*(T p q^2+U p q^2) := by
    rw [Duet.amplitude,Duet.amplitude,show Q+Q-p-q = Q+Q+(0-p-q) by abel]
    exact norm_mix h _ _ _ _ _
  rw [duet_eq,Duet.area]
  simp only [he,←mul_sum,sum_add_distrib,Duet.second]
  ring

theorem duet_add (Q : Site L) (t : ℝ) (T U V W : Duet.Kernel L) (x : Site L) :
    duet Q t (T+U) (V+W) x = duet Q t T V x + duet Q t U W x := by
  funext y z
  simp only [duet,Duet.wing,Duet.canvas,Duet.spread,Duet.amplitude,Pi.add_apply,
    Complex.ofReal_add,add_mul,mul_add,sum_add_distrib,mix]
  ring

end FourLeg
end Moat
