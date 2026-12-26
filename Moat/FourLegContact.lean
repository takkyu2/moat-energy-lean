module

public import Moat.FourLegPacket
public import Moat.FourLegCancel
public import Moat.FourLegFace

/-! # An exact contact identity in the two momentum sectors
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
theorem packet_face (Q : Site L) (t : ℝ) (A B : Array4 L ℝ) (x : Site L) :
    packet Q t A B x x = duet Q t (face (Q+Q) A) (face 0 B) x := by
  funext y z
  rw [packet,duet,wave_face,wave_face]

theorem trace_eq (h : Duet.Axis Q) (t : ℝ) (A B : Array4 L ℝ) (T : Duet.Kernel L)
    (x : Site L) :
    square (packet Q t A B x x + (2*Duet.tone Q t x) • Duet.three Q T x) =
      t^2/4 * (Duet.second (face (Q+Q) A - minus T) +
        Duet.second (face 0 B - plus T)) := by
  rw [←duet_square h t _ _ x,packet_face,←neg_neg ((2*Duet.tone Q t x) • _),
    ←neg_smul,←cancel h,←sub_eq_add_neg]
  apply congrArg square
  rw [sub_eq_iff_eq_add,←duet_add,sub_add_cancel,sub_add_cancel]

theorem second_sign (T : Duet.Kernel L) :
    Duet.second (minus T) ≤ 16*Duet.second T ∧
    Duet.second (plus T) ≤ 16*Duet.second T := by
  have he : 𝑽^2*(∑ q, ∑ p, 8*(T p q^2 + T (-p) (-q)^2)) = 16*Duet.second T := by
    simp only [←mul_sum,sum_add_distrib,Duet.neg_sum,Duet.second]
    ring
  rw [←he]
  constructor
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun q _ =>
      sum_le_sum fun p _ => ?_) (sq_nonneg _)
    rw [minus,Duet.mirror]
    linarith only [sq_nonneg (T p q + T (-p) (-q))]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun q _ =>
    sum_le_sum fun p _ => ?_) (sq_nonneg _)
  rw [plus,Duet.mirror]
  linarith only [sq_nonneg (T p q - T (-p) (-q))]

end FourLeg
end Moat
