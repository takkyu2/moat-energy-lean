module

public import Moat.LoomGram
public import Moat.OffsetEnd

/-! # Geometry of the varying radius with a single lattice-scale floor
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Loom
open Moat.Chords Moat.Tiles Moat.Offset Moat.Ribbon
variable {L : ℕ} [NeZero L] {j i k p q : Site L} {x w α B b Z s t r : ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
variable {f : Site L → ℝ} {A : Duet.Kernel L}
set_option exponentiation.threshold 5000

def radius (w : ℝ) (j : Site L) := w+‖land j‖

def length (w : ℝ) (j : Site L) := √(radius w j)

theorem radius_min (w : ℝ) (j : Site L) : w ≤ radius w j :=
  le_add_of_nonneg_right (norm_nonneg _)

theorem radius_pos (hw : 0 < w) (j : Site L) : 0 < radius w j :=
  hw.trans_le (radius_min w j)

theorem radius_scaled (hw : 0 < w) (j : Site L) :
    radius w j = w*(1+‖location w j‖) := by
  conv_lhs => rw [radius,scaled hw j,norm_smul,Real.norm_eq_abs,abs_of_pos hw]
  ring

theorem length_sq (hw : 0 < w) (j : Site L) : length w j ^ 2 = radius w j :=
  sq_sqrt (radius_pos hw _).le

theorem growth (hw : 0 < w) (hl : 1 ≤ w*L) :
    Growth (length (L:=L) w) (2304*𝑽) := by
  have hv := volume_pos L
  refine ⟨by positivity,fun i => sqrt_pos.mpr (radius_pos hw _),fun t ht => ?_⟩
  by_cases he : (PairLog.disk (length (L:=L) w) t).Nonempty
  · have hh (i : Site L) (hi : i ∈ PairLog.disk (length w) t) :
        radius w i ≤ t^2 := (Real.sqrt_le_iff.mp (mem_filter.mp hi).2).2
    obtain ⟨i,hi⟩ := he
    have ha := (radius_min _ _).trans (hh i hi)
    have hs : PairLog.disk (length w) t ⊆ Track.ball (0 : Site L) (4*t^2) := by
      intro j hj
      refine mem_filter.mpr ⟨mem_univ j,(gap_land j).trans ?_⟩
      unfold radius at hh
      linarith only [hh j hj,hw]
    have hb : 1 ≤ 4*t^2*L :=
      hl.trans (mul_le_mul_of_nonneg_right (by linarith only [hw,ha]) (by positivity))
    exact ((Nat.cast_le.mpr (card_le_card hs)).trans
      (Track.ball_count _ (by positivity) hb)).trans_eq (by ring)
  rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
  positivity

theorem tip_height (hL : 4 ∣ L) (hw : 0 < w) (j : Site L) :
    |Duet.band (𝑺+j)| ≤ 2*radius w j := by
  have he := Drift.g_lipschitz (LZ.Q+land j) LZ.Q
  rw [(carrier_rep hL j).band,add_sub_cancel_left,Offset.tip_g,sub_zero] at he
  exact he.trans (by unfold radius; linarith)

theorem partner (hw : 0 < w) (p j : Site L) :
    |Duet.band (other p j)| ≤ |Duet.band p| + 2*radius w j := by
  have he := Drift.g_lipschitz (land p+land j) (land p)
  rw [add_sub_cancel_left,(actual_rep p).band,←other_band] at he
  unfold radius
  linarith only [he,hw,abs_sub_abs_le_abs_sub (Duet.band (other p j)) (Duet.band p)]

end Loom
end Moat
