module

public import Moat.ArcFillMotion
public import Moat.ArcFillJoin

/-! # The endpoint row is removed with a small four-particle bill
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
include m
theorem Grid.contact (hs : shape Q h D C ρ f A)
    (hq : ∀ k l p q, k+l+p+q = 𝑺+Q → A k l p q ≠ 0 → height q ≤ H) :
    Duet.second (row (𝑺+Q) (A-𝑹) - (face (𝑺+Q) A + swap (face (𝑺+Q) A))) ≤
      loss Z C H ρ h * Slice.radial (𝑺+Q) f A := by
  rw [Slice.cancel (m.same hs),add_sub_cancel_left]
  have hh := (m.extra (inherit hs (β:=β) (Z:=Z))).trans
    (mul_le_mul_of_nonneg_left (m.radial hs hq) m.side_nonneg)
  refine (Slice.pair_bound _).trans ((mul_le_mul_of_nonneg_left
    ((second_sub ..).trans (mul_le_mul_of_nonneg_left (add_le_add (m.main hs hq) hh)
      (by norm_num))) (by norm_num)).trans_eq ?_)
  unfold loss fraction;ring

theorem Grid.pay (hQ : height Q = 0) (hs : shape Q h D C ρ f A)
    (hq : ∀ k l p q, k+l+p+q = 𝑺+Q → A k l p q ≠ 0 → height q ≤ H) :
    let u := fraction Z H h * Slice.radial (𝑺+Q) f A
    Slice.total (𝑺+Q) 𝑹 ≤ u/h^2 ∧
    debt (𝑺+Q) kin 𝑹 ≤ 4*(Z+2+2*C)^2 * u ∧
    debt (𝑺+Q) bend 𝑹 ≤ 9*(4*(Z+2+2*C)^2 * u) := by
  have ht := m.radial hs hq
  have he := (m.motion hQ hs).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  exact ⟨(m.size (inherit hs)).trans (div_le_div_of_nonneg_right ht (sq_nonneg _)),
    he,(bend_bound ..).trans (mul_le_mul_of_nonneg_left he (by norm_num))⟩

end ArcFill
end Moat
