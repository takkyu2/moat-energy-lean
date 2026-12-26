module

public import Moat.CoralResponse
public import Moat.StemModes

/-! # Stability through radial and angular truncations
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Coral
open Moat.Chords Moat.Shear Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k p P q : Site L}
    {w t r η θ α B a b x y u v d δ : ℝ}
local notation "𝑉" => volume L
local notation "𝒔" => Chords.s (L:=L)
local notation "𝒄" => Chords.c (L:=L)
local notation "𝒈" => Tariff.band (L:=L)


open Moat.Fiber

def rad (w : ℝ) (k : Site L) := -(𝒈 k)/w

omit [NeZero L] in
theorem unscale (hw : 0 < w) (k : Site L) : 𝒈 k = -w*rad w k := by
  unfold rad
  field_simp

structure Zone (w η α B : ℝ) : Prop where
  hw : 0 < w
  hw' : w ≤ η^2/8
  hη : 0 < η
  hη' : η ≤ 1/100
  ha : α ≤ 1/4
  hb : 1 ≤ η*B

omit [NeZero L] in
theorem low (z : Zone w η α B) (hp : 1 ≤ rad w p)
    (hj : ∀ o, |jac o p-slope| ≤ 8*w*rad w p + 6*η)
    (hq : gap q p ≤ η*w) (o : Bool) :
    |(-w)*Tariff.low α B w o q - resp price (rad w p)| ≤ 600*η := by
  have hw := z.hw
  have hη := z.hη
  have hη' := z.hη'
  have he : |rad w q - rad w p| ≤ η := by
    unfold rad
    rw [←sub_div,abs_div,abs_of_pos hw,div_le_iff₀ hw,neg_sub_neg]
    exact (Tariff.shift p q).trans ((gap_comm _ _).le.trans hq)
  have hx := (abs_le.mp he)
  have hb : 0 ≤ 4*π*jac o q := by
    have hh : 0 ≤ jac o q := abs_nonneg _
    positivity
  have heq (hf : Far (α/2) (B+1) w q) :
      (-w)*Tariff.low α B w o q = resp (4*π*jac o q) (rad w q) := by
    rw [Tariff.low,ite_eq_left hf,neg_mul,mul_div_cancel₀ _ hw.ne',rad,neg_div,
      show ∀ a b, resp a (-b) = -resp a b from fun a b => by simp [resp,neg_div]]
  by_cases h : 1 ≤ η*rad w p
  · by_cases hf : Far (α/2) (B+1) w q
    · rw [heq hf]
      exact large_resp hη hη' hp h he hb
    rw [Tariff.low,ite_eq_right hf,mul_zero,zero_sub,abs_neg]
    have ht : 0 < rad w p := by linarith
    exact (small_resp price_range.1 ht).trans
      (le_trans ((div_le_iff₀ ht).mpr h) (by linarith))
  have h₁ : 8*w*rad w p ≤ η := by
    linarith only [mul_le_mul_of_nonneg_right z.hw' (by linarith : 0 ≤ rad w p),
      mul_le_mul_of_nonneg_left (le_of_not_ge h) hη.le]
  have h₂ (i : Bool) : |jac i q-slope| ≤ 8*η := by
    apply (abs_sub_le _ (jac i p) _).trans
    have hh : w ≤ 1 := by nlinarith only [z.hw',hη,hη']
    linarith only [(slide i q p).trans hq,mul_le_mul_of_nonneg_left hh hη.le,h₁,hj i]
  have hf : Far (α/2) (B+1) w q := by
    constructor
    · intro i
      linarith only [(abs_le.mp (h₂ i)).1,slope_range.1,hη',z.ha]
    change |𝒈 q| ≤ _
    rw [unscale hw q,abs_mul,abs_neg,abs_of_pos hw,
      abs_of_pos (by linarith : 0 < rad w q),mul_comm w]
    have h₃ : rad w p ≤ B := le_of_mul_le_mul_left ((le_of_not_ge h).trans z.hb) hη
    exact mul_le_mul_of_nonneg_right (by linarith only [h₃,hx.2,hη']) hw.le
  rw [heq hf]
  apply perturb_resp hη hη' hp he hb
  rw [price,←mul_sub,abs_mul,abs_of_pos (show 0 < 4*π by positivity),abs_sub_comm]
  exact (mul_le_mul (show 4*π ≤ 16 by linarith only [pi_lt_four]) (h₂ o)
    (abs_nonneg _) (by norm_num)).trans (by linarith only [hη])

end Coral
end Moat
