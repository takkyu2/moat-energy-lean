module

public import Moat.CanopyBoth

/-! # Annular bounds with a choice of axis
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


def look (o : Bool) (ψ : Wave (Site L)) : Wave (Site L) :=
  if o then rotated ψ else ψ

def read (o : Bool) (T : Tag L) : Tag L := if o then Reed.spinTag T else T

theorem state (hψ : State .hard N ψ) (o : Bool) : State .hard N (look o ψ) := by
  cases o
  · exact hψ
  exact turn_state hψ

theorem energy (ψ : Wave (Site L)) (o : Bool) : kinetic (look o ψ) = kinetic ψ := by
  cases o
  · rfl
  exact turn_kinetic ψ

theorem solo (hs : Solo T) (o : Bool) : Solo (read o T) := by
  cases o
  · exact hs
  exact Reed.swing_free (Equiv.refl Unit) (M:=fun x _ _ => T x) hs

theorem pair (o : Bool) (ψ : Wave (Site L)) (T : Tag L) (f g : Site L → ℝ) :
    P (look o ψ) (read o T) f g = P ψ T (f ∘ Shear.turn o) (g ∘ Shear.turn o) := by
  cases o
  · rfl
  exact Reed.turn_P ψ T f g

theorem axis (hψ : State .hard N ψ) (hm : Free M) (hz : Frame r (pieces L r))
    (p : Spoke.Slice L h (r*τ) r d τ) (he : kinetic ψ ≤ h^2*N)
    (hj : 3 ≤ 4^j*h) (hd : 8*d ≤ τ) (hr : r^2 ≤ d^3) (hs : τ ≤ 1/32)
    (ht : h ≤ t) (ht' : t ≤ r*τ) (htw : t ≤ w) (o : Bool) :
    |line M ψ (Axial.core d w)
        (Screen.front (pieces L r) (Fan.leg τ t ∘ Shear.turn o))| ≤
      price (look o ψ) N j h r d τ t := by
  cases o
  · exact both hψ hm hz p he hj hd hr hs ht ht' htw
  have hx := both (turn_state hψ) (Reed.swing_free (turn L) hm) hz p
    (by rwa [turn_kinetic]) hj hd hr hs ht ht' htw
  rw [Reed.turn_line,core_invariant] at hx
  exact hx

theorem area_turn (o : Bool) (f : Site L → ℝ) : area (f ∘ Shear.turn o) = area f := by
  cases o
  · rfl
  exact Equiv.sum_comp (turn L) (fun k => (f k)^2)

end Canopy
end Moat
