module

public import Moat.ArcFillGrid
public import Moat.ArcFillKinetic

/-! # Motion and size of the repair, uniformly over both choices of sign
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace ArcFill
open FourLeg Slice Chords
variable {Z D β ρ : ℝ}
variable {L : ℕ} [NeZero L] {Q P k l p q x y z u : Site L}
    {t a b c d ε C H r w h : ℝ} {T U : Duet.Kernel L} {f g : Site L → ℝ}
    {A B F G W : Array4 L ℝ} {s : Finset (Site L)}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
set_option exponentiation.threshold 5000
variable (m : Grid L β Z h D H C ρ)
local notation "𝑸" => 𝑺+Q
local notation "𝑹" => repair (𝑺+Q) β Z f A
theorem inherit (hs : shape Q h D C ρ f A) : shape Q h D C ρ f 𝑹 := by
  intro k l p q _ he
  obtain ⟨l',q',hx,ha⟩ := nonempty (live he).1
  exact hs k l' p q' hx ha

include m
theorem Grid.size (hs : shape Q h D C ρ f A) :
    Slice.total (𝑺+Q) A ≤ Slice.radial (𝑺+Q) f A / h^2 :=
  total_le m.low fun k l p q ht ha => (hs k l p q ht ha).1

theorem Grid.motion (hQ : height Q = 0) (hs : shape Q h D C ρ f A) :
    debt (𝑺+Q) kin 𝑹 ≤ 4*(Z+2+2*C)^2 * Slice.radial (𝑺+Q) f 𝑹 := by
  apply Slice.bound
  intro k l p q ht he
  obtain ⟨hh,_,hk,hp⟩ := inherit hs k l p q ht he
  have h₀ := m.low.trans_le hh
  have h₁ := m.factor.pos
  have h₂ := m.wide
  have h₃ := mul_pos h₁ h₀
  have h₄ := mul_le_mul_of_nonneg_right h₂ h₀.le
  have hp' := hp.trans (m.narrow.trans hh)
  have hk' := tip hQ hk
  have hq' : height q ≤ Z*f k := (Loom.arc_low (show Loom.arcLaw β Z (f k) q ≠ 0
    from (live he).2)).2
  have hp'' : height p ≤ 2*1*f k := tip (Offset.tip_height m.box) (by simpa using hp')
  change _ ≤ 4*(Z+2+2*C)^2 * f k^2
  refine four ?_ (emitted ht hp' hk hq') ?_ ?_ <;> linarith only
    [h₀,h₃,h₄,hk',hq',hp'']

end ArcFill
end Moat
