module

public import Moat.ShellMesh

/-! # Normalized tube of any sufficiently small width, on a fixed arc
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Loom
variable {L : ℕ} [NeZero L] {j i k p q : Site L} {x w α B b Z s t r : ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
variable {f : Site L → ℝ} {A : Duet.Kernel L}
set_option exponentiation.threshold 5000

open LogShell Tube Contour

def arcLaw (b Z s : ℝ) : Site L → ℝ := Weave.scaled 1 (Scatter.weight (margin b) (Z*s) s)

theorem arc_pos (b Z s : ℝ) (P : Site L) : 0 ≤ arcLaw b Z s P :=
  Weave.scaled_pos 1 (Scatter.positive _ _ _) P

theorem arc_low (hp : arcLaw b Z s p ≠ 0) : Scatter.Low (margin b) (Z*s) p :=
  Scatter.support (Weave.scaled_support hp)

variable (c : Constants b Z 256) (hL : 4 ∣ L) (hs : 0 < s)
    (hm : 2*Atlas.step L*Z ≤ s) (ht : Z^3*s ≤ 1)
include c hL hs hm ht

theorem arc_sum :
    𝑽 * (s*retainI (ratio 1)) ≤ ∑ P : Site L, Scatter.weight (margin b) (Z*s) s P := by
  have hh : 40*1 ≤ Z*margin (patch b 1) := by simpa [patch] using c.angular
  have hf := mesh_frame c hL le_rfl c.one hh hs hm ht
  simpa only [patch,div_one,retainI] using hf.total (cut_rate le_rfl) (c.charts 1 le_rfl)

theorem arc_total : ∑ p : Site L, arcLaw b Z s p = 1 := by
  have he := arc_sum c hL hs hm ht
  simpa [arcLaw] using Weave.scaled_sum 1
    ((mul_pos (volume_pos L) (mul_pos hs (retainI_pos (ratio_pos le_rfl)))).trans_le he)

theorem arc_cap (p : Site L) : arcLaw b Z s p ≤ Z^2 / 𝑽 / s := by
  have hv := volume_pos L
  have hd := margin_pos c.small
  have hz := c.pos
  have hi := retainI_pos (ratio_pos (show (1:ℝ) ≤ 1 from le_rfl))
  refine (Scatter.capped_normalized hd hs hi (arc_sum c hL hs hm ht) p).trans ?_
  have he : Scatter.ceiling (margin b) ≤ Z := by
    rw [Scatter.ceiling,div_le_iff₀ (by positivity)]
    have ha := mul_le_mul_of_nonneg_right (show 1 ≤ 4*π by linarith only [pi_gt_three])
      (show 0 ≤ Z*margin b by positivity)
    linarith only [ha,c.angular]
  have hu := mul_le_mul_of_nonneg_left (c.retained (x:=1) le_rfl) hz.le
  field_simp
  linarith only [hu,he]

end Loom
end Moat
