module

public import Moat.FarSplitSide

/-! # Position of a scattered momentum relative to a pole
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace FarSplit
open FourLeg Chords SplitLeg
variable {L : ℕ} [NeZero L] {Q P k l p q u v : Site L} {e : Bool}
    {t a b Y w h H D K C ε r ρ β Z : ℝ} {T U : Duet.Kernel L} {A B : Array4 L ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
theorem ball (m : Scatter.Range L r K (a/2) C ε H h D)
    (he : Scatter.prob C H h D v k ≠ 0) :
    gap (k-𝑺) 0 ≤ (8*C)*|Scatter.horiz k| := by
  obtain ⟨hh,_,hj,_⟩ := Scatter.allowed_of_ne he
  let z := k-𝑺
  have hs : Atlas.step L ≤ |Atlas.node z.1| := by
    have hl := m.mesh_le hh
    linarith only [hl,mul_le_mul_of_nonneg_right m.tol' (abs_nonneg (Atlas.node z.1)),
      abs_nonneg (Atlas.node z.1)]
  have hm := le_mul_of_one_le_left (abs_nonneg (Atlas.node z.1)) m.slope
  have ht (i : ZMod L) : |Shear.actual i| ≤ |Atlas.node i|+Atlas.step L := by
    linarith only [Shear.actual_close i,abs_sub_abs_le_abs_sub (Shear.actual i) (Atlas.node i)]
  have hl : ‖Tiles.land z‖ ≤ 2*C*|Atlas.node z.1| := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    change max |Shear.actual z.1| |Shear.actual z.2| ≤ _
    change |Atlas.node z.2| ≤ C*|Atlas.node z.1| at hj
    exact max_le (by linarith only [ht z.1,hm,hs]) (by linarith only [ht z.2,hj,hm,hs])
  exact (Offset.gap_land z).trans ((mul_le_mul_of_nonneg_left hl (by norm_num)).trans_eq
    (by unfold Scatter.horiz z;ring))

end FarSplit
end Moat
