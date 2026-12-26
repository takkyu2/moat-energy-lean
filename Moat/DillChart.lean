module

public import Moat.DillTame
public import Moat.HyssopModel
public import Moat.TariffMove

/-! # Metric control of the chosen periodic representative near the physical ring
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Dill
open Moat.Contour Moat.Transfer
open Moat.LZ hiding gap
variable {C H D x w a p r : ℝ} {β : Transfer.Point → ℝ}
    {v q : Momentum} {t : ℝ}
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

open Moat.Chords Moat.Shear Moat.Tiles Moat.Ribbon Moat.Balsa
variable {L : ℕ} [NeZero L] {i o : Bool} {k u l m j ζ v₀ : Site L}
    {e τ δ θ b h : ℝ} {A Z W : Finset (Site L)}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑺" => spin L o i

theorem actual_bound {i : ZMod L} (h : -(1/8) ≤ c i) : |actual i| ≤ 3*π/4 := by
  by_cases ha : |actual i| ≤ π/2
  · linarith only [ha,pi_pos]
  have hh := Mid.sine_bound_aux (sub_nonneg.mpr (le_of_not_ge ha))
    (by linarith only [actual_max i,pi_pos] : |actual i|-π/2 ≤ 3*π/4)
  rw [sin_sub,sin_pi_div_two,cos_pi_div_two,mul_zero,mul_one,cos_abs,(actual_trig _).1] at hh
  linarith only [hh,h,pi_gt_three]

theorem angular {i j : ZMod L} (hi : -(1/8) ≤ c i) (hj : -(1/8) ≤ c j) :
    |actual i-actual j| ≤ 12*stepDist i j := by
  have hh : |actual i-actual j| ≤ 3*π/2 := by
    linarith only [actual_bound hi,actual_bound hj,abs_sub (actual i) (actual j)]
  rw [←one_mul |actual i-actual j|]
  refine Mid.recover (step_nonneg _ _) zero_le_one hh ?_ ?_
  · rw [one_mul,(actual_trig _).1,(actual_trig _).1]
    exact le_add_of_nonneg_right (abs_nonneg _)
  rw [one_mul,(actual_trig _).2,(actual_trig _).2]
  exact le_add_of_nonneg_left (abs_nonneg _)

omit [NeZero L] in
theorem positive_cos (hk : height k ≤ 1/8) : -(1/8) ≤ c k.1 ∧ -(1/8) ≤ c k.2 := by
  change |c k.1+c k.2-1| ≤ 1/8 at hk
  constructor <;> linarith only [abs_le.mp hk,abs_le.mp (c_range k.1),abs_le.mp (c_range k.2)]

theorem close (hk : height k ≤ 1/8) (hl : height l ≤ 1/8) :
    ‖land k-land l‖ ≤ 12*gap k l := by
  have hx := angular (positive_cos hk).1 (positive_cos hl).1
  have hy := angular (positive_cos hk).2 (positive_cos hl).2
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  change max |actual k.1-actual l.1| |actual k.2-actual l.2| ≤
    12*(stepDist k.1 l.1+stepDist k.2 l.2)
  apply max_le <;> linarith only [hx,hy,step_nonneg k.1 l.1,step_nonneg k.2 l.2]

theorem spin_gap (k l : 𝑲) : gap (𝑺 k) (𝑺 l) = gap k l := by
  have he (k : 𝑲) : (c (-k).1 = c k.1 ∧ s (-k).1 = -s k.1) ∧
      (c (-k).2 = c k.2 ∧ s (-k).2 = -s k.2) := by
    have hh := Offset.neg_rep (actual_rep k)
    unfold Represents at hh
    simp only [Prod.fst_neg,Prod.snd_neg,cos_neg,sin_neg,
      (actual_rep k).1.1,(actual_rep k).1.2,(actual_rep k).2.1,(actual_rep k).2.2] at hh
    exact ⟨⟨hh.1.1.symm,hh.1.2.symm⟩,⟨hh.2.1.symm,hh.2.2.symm⟩⟩
  cases i
  · exact turn_gap o k l
  change gap (-turn o k) (-turn o l) = _
  rw [←turn_gap o k l]
  simp only [gap,stepDist,(he _).1.1,(he _).1.2,(he _).2.1,(he _).2.2,neg_sub_neg,abs_sub_comm]

omit [NeZero L] in
theorem radial_step (hw : 0 < w) (k l : 𝑲) :
    |radialIndex w k - radialIndex w l| ≤ gap k l/w := by
  rw [radialIndex,radialIndex,←sub_div,abs_div,abs_of_pos hw]
  exact div_le_div_of_nonneg_right (Tariff.shift ..) hw.le

end Dill
end Moat
