module

public import Moat.TipSplitLaw
public import Moat.TipSplitTilt

/-! # Four-leg band control using the eccentric support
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
theorem lengths (hL : 4 ∣ L) (hr : ρ ≤ r^2) (hh : H ≤ ρ)
    (ht : placed 𝑺 a H ρ U) (hx : k+l+p+q = 𝒓) (he : main e r U k l p q ≠ 0) :
    legs kin k l p q ≤ 64*r^4 := by
  obtain ⟨hk,hv⟩ := main_live he
  obtain ⟨hp,hq,hn⟩ := last_support ht hv
  obtain ⟨h₁,h₂⟩ := law_live hk
  have hu := parabolic hL e h₁ h₂
  rw [add_sub_cancel] at hu
  have hv' := opposite hL h₁ h₂
  have hg := ArcFill.shift (𝑺-(k-𝑸)) (𝑺-p-q-𝑺)
  have hz : 𝑺-(k-𝑸)+(𝑺-p-q-𝑺) = l := by
    calc
      _ = 𝒓-k-p-q := by abel
      _ = _ := by rw [←hx];abel
  rw [hz] at hg
  have hl : height l ≤ 4*r^2 := by
    linarith only [hg,change_g l (𝑺-(k-𝑸)),hv',hn.2.2,hr]
  refine (ArcFill.four (C:=4) (r:=r^2) ?_ hl ?_ ?_).trans_eq (by ring)
  all_goals linarith only [hu,hp.2,hq.2,hr,hh,sq_nonneg r]

theorem price (hL : 4 ∣ L) (hr : ρ ≤ r^2) (hh : H ≤ ρ)
    (ht : placed 𝑺 a H ρ U) (e : Bool) :
    debt (𝑺+FarSplit.pole L e) kin (main e r U) ≤ 64*r^4 * Slice.total (𝑺+FarSplit.pole L e) (main e r U) := by
  apply Slice.bound
  intro k l p q hx he
  rw [Slice.unit,one_pow,mul_one]
  exact lengths hL hr hh ht hx he

end TipSplit
end Moat
