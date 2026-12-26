module

public import Moat.DuetBlock

/-! # A momentum-space upper bound with no infrared or volume limit left
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Duet
open Moat.Graft
variable {B : ℕ} [NeZero B] {Q p q x : Site B} {a b c d t n : ℝ}
    {f : Site B → ℝ} {T : Site B → Site B → ℝ}

variable {A D G H v : ℝ} {R : ℕ}

def cost (R B : ℕ) (A G : ℝ) :=
  Mosaic.Ramp.speed R B (overhead B A * A) (overhead B A * G)

def loss (R B : ℕ) (t A D : ℝ) :=
  Mosaic.Ramp.pairError R B t (overhead B A * A) (leakage B t A D)

theorem trial (u : Repulsion) (hr : 0 < R) (hb : 2*R ≤ B)
    (h : Axis Q) (hf : ∀ p, f (-p) = f p) (hu : Full Q T)
    (hm : ∑ p, f p = t^2) (ht : 0 ≤ t)
    (ha : level f T ≤ A^2) (ha' : 0 ≤ A)
    (hd : strain t f T ≤ D^2) (hd' : 0 ≤ D)
    (hg : expense Q f T ≤ G^2) (hg' : 0 ≤ G)
    (hn : 0 < n) (hn' : n < 1) (hs : 4*(overhead B A * A) ≤ t)
    (hmass : n + loss R B t A D ≤ (t-4*(overhead B A * A))^2) (hv : 0 < v) :
    reduced u n ≤ (1+9/v)*cost R B A G + (9+v)*loss R B t A D :=
  Mosaic.Ramp.trial u hr hb (test_unit Q f T) (tone_zero h t) (tone_norm h ht)
    (test_ann h hf hu ha ha') (test_contact h hf hu hm ht ha ha' hd hd')
    (test_ga h hf hu ha ha' hg hg') hn hn' hs hmass hv

theorem trial_hard (hr : 0 < R) (hb : 2*R ≤ B)
    (h : Axis Q) (hf : ∀ p, f (-p) = f p) (hu : Full Q T)
    (hm : ∑ p, f p = t^2) (ht : 0 ≤ t)
    (ha : level f T ≤ A^2) (ha' : 0 ≤ A)
    (hd : strain t f T ≤ D^2) (hd' : 0 ≤ D)
    (hg : expense Q f T ≤ G^2) (hg' : 0 ≤ G)
    (hh : expense Q (push f) (lift Q T) ≤ H^2) (hh' : 0 ≤ H)
    (hn : 0 < n) (hn' : n < 1) (hs : 4*(overhead B A * A) ≤ t)
    (hmass : n + loss R B t A D ≤ (t-4*(overhead B A * A))^2) (hv : 0 < v) :
    reduced .hard n ≤ cost R B A G + Mosaic.Ramp.bend R (overhead B A*A) (overhead B A*H)/v +
      (9+v)*loss R B t A D :=
  Mosaic.Ramp.trial_hard hr hb (test_unit Q f T) (tone_zero h t) (tone_norm h ht)
    (test_ann h hf hu ha ha') (test_contact h hf hu hm ht ha ha' hd hd')
    (test_ga h hf hu ha ha' hg hg') (test_ga2 h hf hu ha ha' hh hh') hn hn' hs hmass hv

theorem trial_finite {U : ℝ} (hU : 0 < U) (hr : 0 < R) (hb : 2*R ≤ B)
    (h : Axis Q) (hf : ∀ p, f (-p) = f p) (hu : Full Q T)
    (hm : ∑ p, f p = t^2) (ht : 0 ≤ t)
    (ha : level f T ≤ A^2) (ha' : 0 ≤ A)
    (hd : strain t f T ≤ D^2) (hd' : 0 ≤ D)
    (hg : expense Q f T ≤ G^2) (hg' : 0 ≤ G)
    (hn : 0 < n) (hn' : n < 1) (hs : 4*(overhead B A * A) ≤ t)
    (hmass : n ≤ (t-4*(overhead B A * A))^2) :
    reduced (.finite U hU) n ≤ cost R B A G + U/2*loss R B t A D :=
  Mosaic.Ramp.trial_finite hU hr hb (test_unit Q f T) (tone_zero h t) (tone_norm h ht)
    (test_ann h hf hu ha ha') (test_contact h hf hu hm ht ha ha' hd hd')
    (test_ga h hf hu ha ha' hg hg') hn hn' hs hmass

end Duet
end Moat
