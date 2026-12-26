module

public import Moat.FourLegCharge
public import Moat.SplitLegPrice

/-! # Identifying the sign from the unique low leg next to a pole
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
def label (H a : ℝ) (p : Site L) : ℕ :=
  if H < height p then
    if Bristle.axis p ≤ a/4 then 1 else 2
  else if Bristle.axis p < a/2 then
    if 0 < Chords.s p.1 then 3 else 5
  else 4

theorem sine_neg (i : ZMod L) : Chords.s (-i) = -Chords.s i := by
  have hh := trig_sum i (-i)
  rw [add_neg_cancel,show Chords.c (0:ZMod L) = 1 by simp [Chords.c,angle],
    show Chords.s (0:ZMod L) = 0 by simp [Chords.s,angle]] at hh
  linear_combination -Chords.s (-i) * cs i + Chords.s i * hh.1 - Chords.c i * hh.2

theorem sign (hL : 4 ∣ L) (hρ : ρ < 1/2) (hp : close 𝑺 a H ρ p) :
    0 < Chords.s p.1 := by
  have hx : Chords.s 𝑺.1 = 1 := by
    have ht := (Scatter.tip_trig hL).2.1
    rw [(Atlas.trig (dvd_trans (by decide : 2 ∣ 4) hL) _).2] at ht
    exact ht
  have he := gap_shift (p-𝑺) 0 𝑺
  rw [sub_add_cancel,zero_add] at he
  have hh : |Chords.s p.1-Chords.s 𝑺.1| ≤ gap p 𝑺 :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (le_add_of_nonneg_right (step_nonneg ..))
  rw [hx] at hh
  linarith only [(abs_le.mp hh).1,he,hp.2.2,hρ]

theorem ordered (hL : 4 ∣ L) (hρ : ρ < 1/2)
    (ho : ∀ k l p q, A k l p q ≠ 0 →
      H < height k ∧ Bristle.axis k ≤ a/4 ∧ H < height l ∧ a/4 < Bristle.axis l ∧
      close 𝑺 a H ρ p ∧ regular a H q) : FourLeg.ordered A := by
  refine ⟨label H a,?_,?_⟩
  · intro k l p q he
    obtain ⟨hk,hk',hl,hl',hp,hq⟩ := ho k l p q he
    simp only [label,ite_eq_left hk,ite_eq_left hk',ite_eq_left hl,
      ite_eq_right hl'.not_ge,ite_eq_right hp.2.1.not_gt,ite_eq_left hp.1,
      ite_eq_left (sign hL hρ hp),ite_eq_right hq.2.not_gt,ite_eq_right hq.1.not_gt,and_self]
  intro k l p q he
  have hp := (ho (-k) (-l) (-p) (-q) he).2.2.2.2.1
  have hs := sign hL hρ hp
  change 0 < Chords.s (-p.1) at hs
  rw [sine_neg] at hs
  have hx : close 𝑺 a H ρ (-p) := hp
  unfold close at hx
  rw [Offset.height_neg,Bristle.negative] at hx
  rw [label,ite_eq_right hx.2.1.not_gt,ite_eq_left hx.1,ite_eq_right (by linarith only [hs])]

end FarSplit
end Moat
