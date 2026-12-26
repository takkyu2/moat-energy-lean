module

public import Moat.SplitLegAngle
public import Moat.SplitLegCut

/-! # Exactly one of the low legs lies in the angular gap
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace SplitLeg
open Contour Chords Bristle
open Offset hiding value
variable {L : ℕ} [NeZero L] {Q i j p q k l : Site L} {H a w t r ρ : ℝ}
    {T U : Duet.Kernel L} {f : Site L → ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
local notation "𝕄" => TripleSquare.weight Q (Tiles.mass w)
set_option exponentiation.threshold 5000
def pick (a : ℝ) (p : Site L) : ℝ := if axis p < a/2 then 1 else 0

def first (a : ℝ) (T : Duet.Kernel L) (p q : Site L) := pick a p * T p q

def unique (Q : Site L) (a : ℝ) (T : Duet.Kernel L) :=
  ∀ p q, T p q ≠ 0 → TripleSquare.legs Q (pick a) p q = 1

omit [NeZero L] in
theorem axis_at_tip (p : Site L) : axis p ≤ gap (p-𝑺) 0 := by
  have he : axis (p-𝑺) = axis p := by
    simp [axis,Duet.tip]
  rw [←he]
  exact axis_gap (by simp [axis,Chords.s,angle]) _

theorem triangle (hL : 4 ∣ L) (hk : p+q+k = 𝑺) : axis p ≤ axis q + axis k := by
  have hh := axis_add (q+k) (-𝑺)
  rw [show q+k + -𝑺 = -p by rw [←hk];abel,negative,negative,
    show axis 𝑺 = 0 from tip_jac hL,add_zero] at hh
  exact hh.trans (axis_add ..)

theorem one (hL : 4 ∣ L) (ha : 0 < a) (hh : 0 < H) (hg : H ≤ (a/2)^2)
    (hs : 2*(10^46*(H/(a/2))) < a/2)
    (hl : low 𝑺 H p q)
    (ht : a ≤ axis p ∨ a ≤ axis q ∨ a ≤ axis (𝑺-p-q)) :
    TripleSquare.legs 𝑺 (pick a) p q = 1 := by
  let k := 𝑺-p-q
  have hp : axis p ≤ axis q + axis k := triangle hL (by unfold k;abel)
  have hq : axis q ≤ axis p + axis k := triangle hL (by unfold k;abel)
  have hk : axis k ≤ axis p + axis q := triangle hL (by unfold k;abel)
  change a ≤ axis p ∨ a ≤ axis q ∨ a ≤ axis k at ht
  have hu : axis p < a/2 ∨ axis q < a/2 ∨ axis k < a/2 := by
    by_contra! he
    have hs' : 10^46*(H/(a/2)) < a/2 := by linarith only [ha,hs]
    exact he.1.not_gt (((axis_at_tip p).trans
      (near_tip hL ha hh hg hs' he.2.1 he.2.2 hl.1 hl.2.1 hl.2.2)).trans_lt hs)
  change pick a p + pick a q + pick a k = 1
  unfold pick
  split_ifs <;> norm_num
  all_goals rcases ht with h|h|h <;> rcases hu with h'|h'|h' <;> linarith

end SplitLeg
end Moat
