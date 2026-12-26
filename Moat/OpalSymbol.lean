module

public import Moat.OpalStable
public import Moat.OpalTilt

/-! # Comparing the two symbols with different anchored prices
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Opal
open Moat.Chords Moat.Shear Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k p P q : Site L}
    {w t r η θ α B a b x y u v d δ : ℝ}
local notation "𝑉" => volume L
local notation "𝒔" => Chords.s (L:=L)
local notation "𝒄" => Chords.c (L:=L)
local notation "𝒈" => Tariff.band (L:=L)


open Moat.Coral Moat.Fiber Moat.Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : Skein.Input L Bool E} {μ σ : Site L → ℝ} {H : Bool → Site L → ℝ}

omit [NeZero L] in
theorem sample (z : Zone w η α B) (hk : separated P k) (hp : 1 ≤ rad w p)
    (hj : ∀ o, |jac o p-jac o k| ≤ 8*w*rad w p + 6*η)
    (hq : gap q p ≤ η*w) (o : Bool) :
    |(-w)*Tariff.low α B w o q - resp (rate k o) (rad w p)| ≤ 600*η := by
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
      exact (crude ((rates hk).1 o).1 hb hp he hη' h).trans (by linarith only [hη])
    rw [Tariff.low,ite_eq_right hf,mul_zero,zero_sub,abs_neg]
    have ht : 0 < rad w p := by linarith
    exact (small_resp ((rates hk).1 o).1 ht).trans
      (le_trans ((div_le_iff₀ ht).mpr h) (by linarith))
  have h₁ : 8*w*rad w p ≤ η := by
    linarith only [mul_le_mul_of_nonneg_right z.hw' (by linarith : 0 ≤ rad w p),
      mul_le_mul_of_nonneg_left (le_of_not_ge h) hη.le]
  have h₂ (i : Bool) : |jac i q-jac i k| ≤ 8*η := by
    apply (abs_sub_le _ (jac i p) _).trans
    have hh : w ≤ 1 := by nlinarith only [z.hw',hη,hη']
    linarith only [(slide i q p).trans hq,mul_le_mul_of_nonneg_left hh hη.le,h₁,hj i]
  have hf : Far (α/2) (B+1) w q := by
    constructor
    · intro i
      linarith only [(abs_le.mp (h₂ i)).1,((angles hk).1 i).1,hη',z.ha]
    change |𝒈 q| ≤ _
    rw [unscale hw q,abs_mul,abs_neg,abs_of_pos hw,
      abs_of_pos (by linarith : 0 < rad w q),mul_comm w]
    have h₃ : rad w p ≤ B := le_of_mul_le_mul_left ((le_of_not_ge h).trans z.hb) hη
    exact mul_le_mul_of_nonneg_right (by linarith only [h₃,hx.2,hη']) hw.le
  rw [heq hf]
  have hh : |rate k o-4*π*jac o q| ≤ 144*η := by
    rw [rate,←mul_sub,abs_mul,abs_of_pos (show 0 < 4*π by positivity),abs_sub_comm]
    exact (mul_le_mul (show 4*π ≤ 16 by linarith only [pi_lt_four]) (h₂ o)
      (abs_nonneg _) (by norm_num)).trans (by linarith only [hη])
  apply (Opal.compare ((rates hk).1 o).1 hb hp
    (show 1/2 ≤ rad w q by linarith only [hp,hx.1,hη'])).trans
  linarith only [hh,he,hη]

theorem average {μ : Site L → ℝ} (z : Zone w η α B) (hk : separated P k)
    (hm : Clouded μ η w) (hp : 1 ≤ rad w p)
    (hj : ∀ o, |jac o p-jac o k| ≤ 8*w*rad w p + 6*η) (o : Bool) :
    |(-w)*Stem.mean μ (Tariff.low α B w) o p - resp (rate k o) (rad w p)| ≤ 600*η := by
  have he : (-w)*Stem.mean μ (Tariff.low α B w) o p - resp (rate k o) (rad w p) =
      ∑ q, μ q*((-w)*Tariff.low α B w o (p+q)-resp (rate k o) (rad w p)) := by
    simp only [Stem.mean,mul_sub,sum_sub_distrib,← sum_mul,hm.one,one_mul,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans (b:=∑ q, μ q*(600*η)) (sum_le_sum fun q _ => ?_)
    (by rw [←sum_mul,hm.one,one_mul])
  rw [abs_mul,abs_of_nonneg (hm.pos q)]
  by_cases hq : μ q = 0
  · simp [hq]
  apply mul_le_mul_of_nonneg_left _ (hm.pos q)
  apply sample z hk hp hj
  rw [add_comm]
  have hh := gap_shift q 0 p
  rw [zero_add] at hh
  linarith only [hh,hm.width q hq]

end Opal
end Moat
