module

public import Moat.CanopyCost

/-! # Comparing contributions in the two orientations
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


theorem window (hz : Frame r Z) (he : r ≤ d) (hr' : r^2 ≤ d^3) (hd : 8*d ≤ τ)
    (h₀ : 0 < d) (ht : τ ≤ 1) : Jet.Window r d τ Z (near d) (Fan.band τ) := by
  have hτ : 0 < τ := by linarith
  refine ⟨Fan.sector hz he hd ht,hr',tame_near _ h₀ le_rfl,tame_band h₀ (by linarith),?_,?_⟩
  · intro k hk
    by_contra! hn
    exact hk (shade_off h₀ hn.le)
  intro k hk
  exact ⟨(band_active hτ hk).1,by linarith only [(band_active hτ hk).2,hτ]⟩

theorem main_arc (hψ : State .hard N ψ) (hm : Free M) (hz : Frame r Z)
    (p : Spoke.Slice L h (r*τ) r d τ) (he : kinetic ψ ≤ h^2*N)
    (hj : 3 ≤ 4^j*h) (hd : 8*d ≤ τ) (hr : r^2 ≤ d^3) :
    |Ladder.test M ψ Z (near d) (Fan.band τ) (r*τ) (r*τ)| ≤
      10^159*Spoke.budget ψ N j h r d τ := by
  have hu : r ≤ d := by linarith only [p.factor,p.rpos]
  exact Spoke.fixed hψ hm p (window hz hu hr hd p.dpos p.top) he hj

theorem switch (M : Family L Unit (Site L)) (ψ : Wave (Site L)) (r t : ℝ) (f g : Site L → ℝ) :
    Ladder.test (Reed.swing (turn L) M) (rotated ψ) (pieces L r) f g t t =
      Ladder.test M ψ (pieces L r) (f ∘ turn L) (g ∘ turn L) t t := by
  rw [Ladder.test,Ladder.test,←Relay.cut_front,←Relay.cut_front,Reed.turn_line,
    Reed.turn_cut,Reed.turn_cut]

theorem other_arc (hψ : State .hard N ψ) (hm : Free M) (hz : Frame r (pieces L r))
    (p : Spoke.Slice L h (r*τ) r d τ) (he : kinetic ψ ≤ h^2*N)
    (hj : 3 ≤ 4^j*h) (hd : 8*d ≤ τ) (hr : r^2 ≤ d^3) (hs : τ ≤ 1/32) :
    |Ladder.test M ψ (pieces L r) (near d ∘ turn L) (Fan.band τ) (r*(1/4)) (r*(1/4))| ≤
      loss L N r (r*(1/4)) τ + 10^159*(32*Spoke.budget ψ N j h r d τ) := by
  have ht : τ ≤ 1/4 := by linarith
  have q := fourth p ht
  have ha : UnitMask (Fan.band (1/4) ∘ turn L) :=
    fun k => band_unit (by norm_num) _
  have hb : UnitMask (near d ∘ turn L) := fun k => near_range ..
  have hx := label hψ hm hz p.tau ha (tame_band p.tau le_rfl) hb q.layer
    (orthogonal (by linarith only [q.layer.le,q.layer.small]) p.tau hs)
  rw [←switch] at hx
  have hm' := Reed.swing_free (turn L) (weight_free hm (band_unit p.tau))
  have hu := main_arc (turn_state hψ) hm' hz q (by rwa [turn_kinetic]) hj (hd.trans ht) hr
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans hx)).trans
    (add_le_add le_rfl (hu.trans (mul_le_mul_of_nonneg_left (compare hψ he p ht j)
      (by positivity))))

end Canopy
end Moat
