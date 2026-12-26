module

public import Moat.SliceHead
public import Moat.OffsetWidth

/-! # Heights of the re-emitted legs at either total momentum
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
theorem shift (p q : Site L) : gap (p+q) p ≤ 2*gap q 0 := by
  simpa only [zero_add,add_comm q p] using gap_shift q 0 p

theorem split (hx : k+l+p+q = 𝑺+Q) (hp : gap (p-𝑺) 0 ≤ r) (hk : gap (k-Q) 0 ≤ C*r) :
    gap l (-q) ≤ 2*r + 2*(C*r) := by
  have he : l = (-q-(k-Q))-(p-𝑺) := by
    calc
      l = (k+l+p+q)-k-p-q := by abel
      _ = _ := by rw [hx];abel
  rw [he]
  exact (gap_tri _ (-q-(k-Q)) _).trans (add_le_add
    ((Cloud.gap_back ..).trans (mul_le_mul_of_nonneg_left hp (by norm_num)))
    ((Cloud.gap_back ..).trans (mul_le_mul_of_nonneg_left hk (by norm_num))))

theorem emitted (hx : k+l+p+q = 𝑺+Q) (hp : gap (p-𝑺) 0 ≤ r) (hk : gap (k-Q) 0 ≤ C*r)
    (hq : height q ≤ Z*r) : height l ≤ (Z+2+2*C)*r := by
  have he := change_g l (-q)
  rw [Offset.height_neg] at he
  linarith only [he,split hx hp hk,hq]

theorem tip (hQ : height Q = 0) (hk : gap (k-Q) 0 ≤ C*r) :
    height k ≤ 2*C*r := by
  have he := shift Q (k-Q)
  rw [show Q + (k-Q) = k by abel] at he
  linarith only [change_g k Q,he,hQ,hk]

end ArcFill
end Moat
