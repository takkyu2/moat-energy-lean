module

public import Moat.AcrossLift

/-! # Control of the remote sine on the support of the multiplier
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Across
open Moat.Chords Moat.Side
variable {L : ℕ} [NeZero L] {k l k' l' : Site L} {d t r u v : ℝ}


omit [NeZero L] in
theorem scale_small (hd : 0 < d) (hd' : d ≤ 1) (ht' : 100000000*t ≤ d^2)
    (P : Site L) : 100000000*t ≤ scale d P :=
  ht'.trans ((by nlinarith : d^2 ≤ d).trans (scale_le ..))

theorem nearby_active (hd : 0 < d) (hd' : d ≤ 1) (ht : 0 ≤ t) (ht' : 100000000*t ≤ d^2)
    (hk : Thin (3*t) k) (hl : Thin t l)
    (hk' : Thin (80*t) k') (hl' : Thin (80*t) l')
    (hg : gap (k+l) (k'+l') ≤ 80*t) (he : Active d k' l') :
    |s k.2| ≤ 10*scale d (k+l) := by
  obtain ⟨hr,hu⟩ := he.ratio hd
  have hh := pow_le_pow_left₀ (by positivity) he.2 2
  have hm : t ≤ 1/100000000 := by nlinarith only [ht',hd,hd']
  have he' := matching_any hr (by positivity : 0 ≤ 80*t) (by linarith) hk' hl' hu rfl
    (hk.trans (by linarith)) (hl.trans (by linarith)) ((gap_comm ..).trans_le hg)
  have hb := (he'.max_sine hr hu rfl (by linarith)).1
  have hs := he.scale_lower (by linarith) hk'
  have hx := (abs_le.mp ((scale_step d _ _).trans hg)).1
  linarith only [scale_small hd hd' ht' (k+l),hb,hs,hx,ht]

theorem nearby_raw (hd : 0 < d) (hd' : d ≤ 1) (ht : 0 ≤ t) (ht' : 100000000*t ≤ d^2)
    (hk : Thin (3*t) k) (hl : Thin t l)
    (hk' : Thin (80*t) k') (hl' : Thin (80*t) l')
    (hg : gap (k+l) (k'+l') ≤ 80*t) (he : cross d k' l' ≠ 0) :
    |s k.2| ≤ 10*scale d (k+l) := by
  rcases active_of_ne hd he with ha|ha
  · exact nearby_active hd hd' ht ht' hk hl hk' hl' hg ha
  rw [add_comm k' l'] at hg
  exact nearby_active hd hd' ht ht' hk hl hl' hk' hg ha

theorem nearby_lift (hd : 0 < d) (hd' : d ≤ 1) (ht : 0 ≤ t) (ht' : 100000000*t ≤ d^2)
    (hk : Thin (3*t) k) (hl : Thin t l) {P : Site L}
    (hg : gap (k+l) P ≤ 32*t) (he : lift d P ≠ 0) :
    |s k.2| ≤ 10*scale d (k+l) := by
  have hm : distanceTo P (best P) ≤ 36*t := by
    refine (best_le P (k,l)).trans ?_
    change height k + height l + gap P (k+l) ≤ _
    rw [gap_comm]
    change height k ≤ _ at hk
    change height l ≤ _ at hl
    linarith
  unfold distanceTo radius at hm
  have h₁ := height_nonneg (best P).1
  have h₂ := height_nonneg (best P).2
  have h₃ := gap_nonneg P ((best P).1+(best P).2)
  refine nearby_raw hd hd' ht ht' hk hl ?_ ?_ ?_ (lift_support hd hd' he)
  · change height _ ≤ _
    linarith
  · change height _ ≤ _
    linarith
  linarith only [gap_tri (k+l) P ((best P).1+(best P).2),h₁,h₂,hg,hm,ht]

end Across
end Moat
