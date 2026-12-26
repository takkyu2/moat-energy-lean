module

public import Moat.CanopyTurn

/-! # Both axial components against one annulus
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Canopy
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan
open Moat.Ladder Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}


def price (ψ : Wave (Site L)) (N j : ℕ) (h r d τ t : ℝ) :=
  33*10^159*Spoke.budget ψ N j h r d τ +
    44000*Ladder.fee L r (h*√N) (count ψ h τ) t + loss L N r (r*(1/4)) τ

theorem core_line (M : Family L Unit (Site L)) (ψ : Wave (Site L)) (Z : Finset (Site L))
    (d τ t w : ℝ) :
    line M ψ (Axial.core d w) (Screen.front Z (Fan.leg τ t)) =
      Ladder.test M ψ Z (near d ∘ turn L) (Fan.band τ) w t +
      Ladder.test M ψ Z (near d) (Fan.band τ) w t := by
  have h : Axial.core (L:=L) d w = cut (shell L w) (near d ∘ turn L) +
      cut (shell L w) (near d) := by
    funext k
    rw [Axial.core,Fintype.sum_bool]
    rfl
  rw [h,Fan.leg,Relay.cut_front,Ladder.test,Ladder.test,line,line,line,←sum_add_distrib]
  exact sum_congr rfl fun i _ => Record.P_add ψ _ _ _ _

theorem both (hψ : State .hard N ψ) (hm : Free M) (hz : Frame r (pieces L r))
    (p : Spoke.Slice L h (r*τ) r d τ) (he : kinetic ψ ≤ h^2*N)
    (hj : 3 ≤ 4^j*h) (hd : 8*d ≤ τ) (hr : r^2 ≤ d^3) (hs : τ ≤ 1/32)
    (ht : h ≤ t) (ht' : t ≤ r*τ) (htw : t ≤ w) :
    |line M ψ (Axial.core d w) (Screen.front (pieces L r) (Fan.leg τ t))| ≤
      price ψ N j h r d τ t := by
  have hl : Ribbon.Layer L r t := ⟨p.pos.trans_le ht,ht'.trans p.layer.le,p.layer.small,
    p.mesh.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))⟩
  have hu := main_arc hψ hm hz p he hj hd hr
  have hv := other_arc hψ hm hz p he hj hd hr hs
  have h₁ : UnitMask (near (L:=L) d) := near_range d
  have h₂ : UnitMask ((near d) ∘ turn L) := fun k => h₁ (turn L k)
  have hx := adjust hψ hm hz p.pos he h₁ (local_band p.tau) hl ht' p.layer.le htw
  have hy := adjust hψ hm hz p.pos he h₂ (local_band p.tau) hl
    (ht'.trans (mul_le_mul_of_nonneg_left (by linarith : τ ≤ 1/4) p.rpos.le))
    (fourth p (by linarith)).layer.le htw
  rw [core_line]
  refine (abs_add_le ..).trans ((add_le_add
    (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans hy))
    (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans hx))).trans ?_)
  exact (add_le_add (add_le_add le_rfl hv) (add_le_add le_rfl hu)).trans_eq (by
    unfold price
    ring)

theorem core_invariant (d w : ℝ) :
    Axial.core d w ∘ turn L = Axial.core d w := by
  have h : Axial.cap d w true ∘ turn L = Axial.cap d w false := by
    rw [←Reed.turn_cap]
    rfl
  funext k
  simp only [Function.comp_apply,Axial.core,Fintype.sum_bool]
  exact (congrArg₂ (· + ·) (congrFun h k) (congrFun (Reed.turn_cap d w) k)).trans (add_comm ..)

end Canopy
end Moat
