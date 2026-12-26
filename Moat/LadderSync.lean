module

public import Moat.LadderLine

/-! # Synchronized changes in the inner transverse test
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Ladder
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan

variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}


variable {rep : Repulsion}

theorem sync (hψ : State rep N ψ) (hm : Free M) (hz : Frame r Z)
    (hh : 0 < h) (he : kinetic ψ ≤ h^2*N) (hf : UnitMask f) (hg : Local τ g)
    (hl : Ribbon.Layer L r t) (htv : t ≤ v) (hv : v ≤ r) :
    |test M ψ Z f g v v - test M ψ Z f g t t| ≤
      20000*fee L r (h*√N) (count ψ h τ) t := by
  have hn := count_pos ψ h τ
  refine (Ladder.series (U:=fun u => test M ψ Z f g u u) (L:=L) hl.pos htv
    (by positivity : 0 ≤ h*√N) hn (by norm_num : (0:ℝ) ≤ 10000) r ?_).trans_eq (by ring)
  intro a b ha hab hb hb'
  have hu (z : ℝ) (he : t ≤ z) (hz' : z ≤ v) : Ribbon.Layer L r z :=
    ⟨hl.pos.trans_le he,hz'.trans hv,hl.small,
      hl.mesh.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))⟩
  have h₁ := near_move hψ hm hz hh he hf hg (hu b (ha.trans hab) hb')
    (hl.pos.trans_le ha) hab hb
  have h₂ := far_move hψ hm hz hh he hf hg (hu a ha (hab.trans hb'))
    (hl.pos.trans_le ha) hab (by linarith only [ha,hl.pos])
  exact (abs_sub_le _ (test M ψ Z f g a b) _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem adjust (hψ : State rep N ψ) (hm : Free M) (hz : Frame r Z)
    (hh : 0 < h) (he : kinetic ψ ≤ h^2*N) (hf : UnitMask f) (hg : Local τ g)
    (hl : Ribbon.Layer L r t) (htv : t ≤ v) (hv : v ≤ r) (htw : t ≤ w) :
    |test M ψ Z f g w t - test M ψ Z f g v v| ≤
      22000*fee L r (h*√N) (count ψ h τ) t := by
  have h₁ := near_move hψ hm hz hh he hf hg hl hl.pos htw (by linarith only [hl.pos])
  have h₂ := sync hψ hm hz hh he hf hg hl htv hv
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ (test M ψ Z f g t t) _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem window (hz : Frame r Z) (hr : r ≤ d^2) (hd : 8*d ≤ τ)
    (h₀ : 0 < d) (ht : τ ≤ 1) : Jet.Window r d τ Z (near d) (Fan.band τ) := by
  have hτ : 0 < τ := by linarith
  have he : r ≤ d := by nlinarith
  have hr' : r^2 ≤ d^3 := by
    rw [sq,pow_succ d 2]
    exact mul_le_mul hr he hz.1.le (sq_nonneg _)
  refine ⟨Fan.sector hz he hd ht,hr',tame_near _ h₀ le_rfl,tame_band h₀ (by linarith),?_,?_⟩
  · intro k hk
    by_contra! hn
    exact hk (shade_off h₀ hn.le)
  intro k hk
  exact ⟨(band_active hτ hk).1,by linarith only [(band_active hτ hk).2,hτ]⟩

theorem transverse (hψ : State .hard N ψ) (hm : Free M) (hz : Frame r Z)
    (p : Spoke.Slice L h (r*τ) r d τ) (he : kinetic ψ ≤ h^2*N)
    (hj : 3 ≤ 4^j*h) (hd : 8*d ≤ τ) (hr : r ≤ d^2)
    (ht : h ≤ t) (ht' : t ≤ r*τ) (htw : t ≤ w) :
    |line M ψ (innerCut L d w) (Screen.front Z (leg τ t))| ≤
      10^159*Spoke.budget ψ N j h r d τ +
        22000*fee L r (h*√N) (count ψ h τ) t := by
  have h₀ := p.pos
  have hl : Ribbon.Layer L r t := ⟨h₀.trans_le ht,ht'.trans p.layer.le,p.layer.small,
    p.mesh.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))⟩
  have hw := window hz hr hd p.dpos p.top
  have hx := adjust hψ hm hz h₀ he hw.inner.1 (local_band p.tau) hl ht' p.layer.le htw
  have hu := Spoke.fixed hψ hm p hw he hj
  rw [Fan.leg,Relay.cut_front]
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans hx)).trans
    ((add_le_add le_rfl hu).trans_eq (add_comm ..))

end Ladder
end Moat
