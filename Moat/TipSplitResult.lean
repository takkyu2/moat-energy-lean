module

public import Moat.TipSplitSize
public import Moat.TipSplitPrice

/-! # Contact, occupation and two derivative estimates for the tip leg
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
theorem result (hL : 4 ∣ L) (hi : 0 < H) (hl : 1 ≤ H*L)
    (hr : 0 < r) (hu : r ≤ 1) (hp : ρ ≤ r^2) (hh : H ≤ ρ)
    (ht : placed 𝑺 a H ρ U) (hs : Slice.swap (last U) = last U) (e : Bool) :
    let V := main e r U
    let P := 𝑺 + FarSplit.pole L e
    Slice.total P V ≤ 16/r^3 * Duet.second U ∧
    debt P kin V ≤ 1024*r * Duet.second U ∧
    debt P bend V ≤ 9*(1024*r * Duet.second U) ∧
    Duet.second (row P V - last U) ≤ 655360000*H/r^3 * Duet.second U := by
  have ht₁ := size hr hu e U
  have ht₂ := ((price hL hp hh ht e).trans (mul_le_mul_of_nonneg_left ht₁
    (by positivity))).trans_eq (show _ = 1024*r*Duet.second U by field_simp;ring)
  exact ⟨ht₁,ht₂,(ArcFill.bend_bound ..).trans (mul_le_mul_of_nonneg_left ht₂
    (by norm_num)),trace hi hl hr hu ht hs e⟩

end TipSplit
end Moat
