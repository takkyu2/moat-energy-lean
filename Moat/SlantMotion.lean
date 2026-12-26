module

public import Moat.SlantAxes

/-! # Control of the radial displacement using tangency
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

theorem abscissa (hu : 0 ≤ u) (hu' : u ≤ 4)
    (hx : |x+(u-2)*y| ≤ r/10^8) (hy : |y| ≤ a/10^8) :
    |x| ≤ (r+2*a)/10^8 := by
  have he := mul_le_mul (show |u-2| ≤ 2 by rw [abs_le];constructor <;>linarith)
    hy (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at he
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp hx]

theorem gap_le (hm : FitsWidth L r m) (hn : FitsWidth L a n) (hu : 0 ≤ u) (hu' : u ≤ 4)
    (hz : z ∈ box L u m n) (k : Site L) : gap (k+z) k ≤ r+a := by
  obtain ⟨x,y,hx,hy,ha,hb⟩ := axes hm hn hu hu' hz
  exact (moved hx hy k).trans (by linarith only [abscissa hu hu' ha hb,hb,hm.pos,hn.pos])

def Aligned (u p : ℝ) (k : Site L) := |s k.2 - (u-2)*s k.1| ≤ 10^5*p

theorem push (hm : FitsWidth L r m) (hn : FitsWidth L a n) (hu : 0 ≤ u) (hu' : u ≤ 4)
    (hp : 0 < p) (hpa : p*a ≤ r) (ha : a^2 ≤ r) (hrt : r ≤ t)
    (hk : k ∈ shell L t) (he : Aligned u p k)
    (hz : z ∈ box L u m n) : k+z ∈ shell L (3*t) := by
  obtain ⟨x,y,hx,hy,h₁,h₂⟩ := axes hm hn hu hu' hz
  have hg := abscissa hu hu' h₁ h₂
  have hh := mul_le_mul (s_range k.1) h₁ (abs_nonneg _) zero_le_one
  have hi := mul_le_mul (show |s k.2 - (u-2)*s k.1| ≤ 10^5*p from he)
    h₂ (abs_nonneg _) (by positivity)
  rw [←abs_mul] at hh hi
  have hs : |s k.1*x + s k.2*y| ≤ r/2 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hh,abs_le.mp hi,hm.pos,hpa]
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hg 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₃ h₄
  refine mem_shell.mpr ((height_shift hx hy k).trans ?_)
  linarith only [show height k ≤ t from mem_shell.mp hk,hs,h₃,h₄,
    mul_le_mul_of_nonneg_left hm.lim hm.pos.le,sq_nonneg (r-2*a),ha,hrt,hm.pos]

end Slant
end Moat
