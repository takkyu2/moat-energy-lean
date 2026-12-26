module

public import Moat.DahliaSum

/-! # Weighted sums with a uniform interior estimate and a coarse exterior estimate
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dahlia
open Moat.Chords Moat.Shear Moat.Spectral Moat.Across Moat.Pane
variable {L N : ℕ} [NeZero L] {k z l q u v : Site L} {i j : ZMod L} {o : Bool}
    {e b θ t x y w a d r h D R : ℝ} {Z : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑲" => Site L
local notation "𝑱" => Axial.Label L
local notation "𝑽" => volume L
set_option maxHeartbeats 700000
set_option exponentiation.threshold 6000

variable {S : Finset (Site L)} {α σ C : ℝ}
open Moat.Aster

def density (w : ℝ) (z : 𝑲) := weight w z / 𝑽

theorem density_pos (hw : 0 < w) (z : 𝑲) : 0 < density w z :=
  div_pos (weight_pos hw _) (volume_pos _)

theorem sum_le (hw : 0 < w) (hl : 1 ≤ w*L) (hb : 0 < b) (hl' : 1 ≤ b*L)
    (hθ : 4*θ ≤ 1/2) (o : Bool) :
    ∑ z ∈ zone L b θ o, density w z ≤ 1024*b/w+8*(√(4*θ)+1/L) := by
  unfold density
  rw [←sum_div,div_le_iff₀ (volume_pos L)]
  exact total hw hl hb hl' hθ o

theorem gather (hw : 0 < w) (hw' : w ≤ h) (hD : 0 ≤ D) (ha : 0 ≤ a)
    (h₁ : ∑ z ∈ S, density w z ≤ R) (h₂ : ∑ z ∈ S, density h z ≤ t)
    (F : 𝑲 → ℝ) (hF : ∀ z, z ∉ S → F z = 0)
    (hf : ∀ z, gap z 0 ≤ h → F z ≤ D) (hg : ∀ z, h < gap z 0 → F z ≤ a) :
    (∑ z, density w z*F z) ≤ R*D + t*a := by
  rw [←sum_subset (subset_univ S) (fun z _ hz => by rw [hF z hz,mul_zero])]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right h₁ hD)
    (mul_le_mul_of_nonneg_right h₂ ha))
  rw [sum_mul,sum_mul,←sum_add_distrib]
  have hh := hw.trans_le hw'
  refine sum_le_sum fun z _ => ?_
  rcases le_or_gt (gap z 0) h with hz|hz
  · exact (mul_le_mul_of_nonneg_left (hf z hz) (density_pos hw _).le).trans
      (le_add_of_nonneg_right (mul_nonneg (density_pos hh _).le ha))
  have he : density w z = density h z := by
    unfold density weight
    rw [max_eq_right (pow_le_pow_left₀ hw.le (hw'.trans hz.le) 2),
        max_eq_right (pow_le_pow_left₀ hh.le hz.le 2)]
  rw [he]
  exact (mul_le_mul_of_nonneg_left (hg z hz) (density_pos hh _).le).trans
    (le_add_of_nonneg_left (mul_nonneg (density_pos hh _).le hD))

end Dahlia
end Moat
