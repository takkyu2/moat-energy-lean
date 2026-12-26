module

public import Moat.SlantStack
public import Moat.AtlasNode

/-! # Exact signed translations and Taylor control on the grid
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Slant

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
variable {m n : ℕ} {z : Site L}
open Moat.Atlas
variable {i j : ZMod L} {x y : ℝ}

def Turn (i : ZMod L) (x : ℝ) := cos x = c i ∧ sin x = s i

omit [NeZero L] in
theorem turn_nat (hm : m < L) : Turn (m:ZMod L) (step L*m) := by
  rw [show step L*m = angle (m:ZMod L) by rw [angle,step,ZMod.val_natCast_of_lt hm];ring]
  exact ⟨rfl,rfl⟩

theorem Turn.sub (hi : Turn i x) (hj : Turn j y) : Turn (i-j) (x-y) := by
  have he := trig_sum (i-j) j
  rw [sub_add_cancel] at he
  rw [Turn,cos_sub,sin_sub,hi.1,hi.2,hj.1,hj.2,he.1,he.2]
  constructor
  · linear_combination c (i-j) * cs j
  linear_combination s (i-j) * cs j

theorem Turn.add (hi : Turn i x) (j : ZMod L) : Turn (j+i) (angle j+x) := by
  rw [Turn,cos_add,sin_add,hi.1,hi.2]
  exact ⟨(trig_sum j i).1.symm,(add_comm ..).trans (trig_sum j i).2.symm⟩

theorem Turn.dist (hi : Turn i x) (j : ZMod L) : stepDist (j+i) j ≤ 2*|x| := by
  have hc := abs_cos_sub_cos_le (angle j+x) (angle j)
  have hs := abs_sin_sub_sin_le (angle j+x) (angle j)
  rw [(hi.add j).1,add_sub_cancel_left] at hc
  rw [(hi.add j).2,add_sub_cancel_left] at hs
  rw [two_mul]
  exact add_le_add hc hs

theorem Turn.taylor (hi : Turn i x) (j : ZMod L) :
    |c (j+i) - c j + s j*x| ≤ x^2 := by
  rw [←(hi.add j).1]
  exact Atlas.cos_taylor ..

theorem moved (hx : Turn z.1 x) (hy : Turn z.2 y) (k : Site L) :
    gap (k+z) k ≤ 2*|x|+2*|y| := add_le_add (hx.dist _) (hy.dist _)

theorem height_shift (hx : Turn z.1 x) (hy : Turn z.2 y) (k : Site L) :
    height (k+z) ≤ height k + |s k.1*x + s k.2*y| + x^2 + y^2 := by
  change |c (k.1+z.1) + c (k.2+z.2) - 1| ≤ |c k.1 + c k.2 - 1| + _ + _ + _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (hx.taylor k.1),abs_le.mp (hy.taylor k.2),
    abs_le.mp (le_refl |c k.1 + c k.2 - 1|),abs_le.mp (le_refl |s k.1*x + s k.2*y|)]

end Slant
end Moat
