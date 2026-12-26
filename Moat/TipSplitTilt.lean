module

public import Moat.FarSplitResult

/-! # Anisotropic bounds on both sides of the horizontal poles
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace TipSplit
open FourLeg Chords SplitLeg
variable {L : ℕ} [NeZero L] {Q P k l p q u v : Site L} {e : Bool}
    {t a b Y w h H D K C ε r ρ β Z : ℝ} {T U : Duet.Kernel L} {A B : Array4 L ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
variable {i j : ZMod L}
local notation "𝑸" => FarSplit.pole L e
local notation "𝒓" => 𝑺+FarSplit.pole L e
theorem trig (hL : 4 ∣ L) (e : Bool) :
    Chords.c (FarSplit.pole L e).1 = 0 ∧ Chords.c (FarSplit.pole L e).2 = 1 ∧
    Chords.s (FarSplit.pole L e).2 = 0 := by
  have h₂ := dvd_trans (by decide : 2 ∣ 4) hL
  obtain ⟨h₁,_,h₃,h₄⟩ := Scatter.tip_trig hL
  have hv := Scatter.cos_neg h₂ 𝑺.1
  rw [(Atlas.trig h₂ _).1] at h₁ h₃
  rw [(Atlas.trig h₂ _).2] at h₄
  rw [(Atlas.trig h₂ _).1,(Atlas.trig h₂ _).1] at hv
  cases e
  · exact ⟨h₁,h₃,h₄⟩
  change Chords.c (-𝑺.1) = 0 ∧ Chords.c (-𝑺.2) = 1 ∧ Chords.s (-𝑺.2) = 0
  rw [show -𝑺.2 = 𝑺.2 by simp [Duet.tip]]
  exact ⟨hv.trans h₁,h₃,h₄⟩

theorem parabolic (hL : 4 ∣ L) (e : Bool)
    (hi : |angle p.1| ≤ r^2) (hj : |angle p.2| ≤ r) :
    height (FarSplit.pole L e + p) ≤ 2*r^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := trig hL e
  have he := Atlas.cos_taylor 0 (angle p.2)
  rw [zero_add,cos_zero,sin_zero,zero_mul,add_zero] at he
  have hy : |Chords.c p.2 - 1| ≤ r^2 := he.trans (by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hj 2)
  have hx : |Chords.s (FarSplit.pole L e).1 * Chords.s p.1| ≤ r^2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (s_range _)).trans
      (abs_sin_le_abs.trans hi)
  change |Chords.c ((FarSplit.pole L e).1+p.1)+Chords.c ((FarSplit.pole L e).2+p.2)-1| ≤ _
  rw [c_sum,c_sum,h₁,h₂,h₃]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hy).1,(abs_le.mp hy).2]

theorem opposite (hL : 4 ∣ L) (hi : |angle p.1| ≤ r^2) (hj : |angle p.2| ≤ r) :
    height (𝑺-p) ≤ 2*r^2 := by
  have he := parabolic hL true hi hj
  change height (-𝑺+p) ≤ _ at he
  rw [show -𝑺+p = -(𝑺-p) by abel,Offset.height_neg] at he
  exact he

end TipSplit
end Moat
