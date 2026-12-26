module

public import Moat.LoomRepair

/-! # Simultaneous mass, trimer and dispersion costs of the signed correction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Loom
open Moat.Chords Moat.Tiles Moat.Offset Moat.Ribbon
variable {L : ℕ} [NeZero L] {j i k p q : Site L} {x w α B b Z s t r : ℝ}
local notation "𝑽" => Moat.volume L
local notation "𝑺" => Duet.tip L
variable {f : Site L → ℝ} {A : Duet.Kernel L}
set_option exponentiation.threshold 5000

def tariff (w : ℝ) (p : Site L) := TripleSquare.dispersion (Tiles.mass w) p + w^2

omit [NeZero L] in
theorem tariff_nonneg (w : ℝ) (p : Site L) : 0 ≤ tariff w p := by
  unfold tariff TripleSquare.dispersion Tiles.mass Contour.cost Contour.J
  positivity

theorem tariff_small (hw : 0 < w) (hz : 1 ≤ Z) (j : Site L)
    (hp : |Duet.band p| ≤ 3*Z*radius w j) :
    tariff w p ≤ 30*Z^2 * radius w j^2 := by
  have ht := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at ht
  have hs := (pow_le_pow_left₀ hw.le (radius_min w j) 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hz (n:=2)))
  unfold tariff TripleSquare.dispersion Tiles.mass
  linarith only [ht,hs,sq_nonneg w,
    mul_le_mul_of_nonneg_left (LZ.cost_le (momentum p)) (sq_nonneg w)]

theorem weighted (d : Site L → ℝ) (hd : ∀ p, 0 ≤ d p) (A : Duet.Kernel L) :
    TripleSquare.weight 𝑺 d (Weave.sweep 𝑺 A) ≤ 6*𝑽^2 * Weave.price 𝑺 d A := by
  rw [TripleSquare.weight_eq (Weave.symmetric ..)]
  have hh := mul_le_mul_of_nonneg_left (Weave.pay_le 𝑺 A hd) (sq_nonneg 𝑽)
  unfold Weave.pay Weave.last at hh
  linarith only [hh]

variable (s₀ : Space L w b Z)
include s₀

theorem Space.price (j p : Site L) (hp : fan w b Z j p ≠ 0) :
    Weave.toll 𝑺 (tariff w) (𝑺+j) p ≤ 90*Z^2*radius w j^2 := by
  have hh := s₀.factor.one
  have hw := s₀.width
  have hm := le_mul_of_one_le_left (radius_pos hw j).le hh
  have ha := (fan_support hp).2.trans (mul_le_mul_of_nonneg_left
    (min_le_left ..) s₀.factor.pos.le)
  have h₁ := tariff_small hw hh j (p:=𝑺+j) (by linarith only [hm,Loom.tip_height s₀.box hw j,radius_pos hw j])
  have h₂ := tariff_small hw hh j (p:=p) (by linarith only [ha,hm,radius_pos hw j])
  have h₃ := tariff_small hw hh j (p:=other p j)
    (by linarith only [ha,hm,partner hw p j])
  rw [Weave.toll,Weave.last,show 𝑺-(𝑺+j)-p = other p j by unfold other;abel]
  linarith only [h₁,h₂,h₃]

theorem Space.single (f : Site L → ℝ) (j : Site L) :
    ∑ p, Weave.toll 𝑺 (tariff w) (𝑺+j) p * deposit w b Z f (𝑺+j) p ^ 2 ≤
      (90*Z^2*radius w j^2)*(f j/(2*𝑽))^2 * (Z^6/𝑽/radius w j) := by
  have hm := Weave.prob_sq (fan_nonneg w b Z j) (s₀.total j) (s₀.cap j)
  rw [length_sq s₀.width] at hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [deposit,add_sub_cancel_left]
  by_cases he : fan w b Z j p = 0
  · simp [he]
  exact (mul_le_mul_of_nonneg_right (s₀.price j p he)
    (sq_nonneg (f j*fan w b Z j p/(2*𝑽)))).trans_eq (by ring)

theorem Space.tariff (f : Site L → ℝ) :
    TripleSquare.weight 𝑺 (Loom.tariff w) (repair w b Z f) ≤ 135*Z^8*norm w f := by
  refine (weighted _ (tariff_nonneg w) _).trans ?_
  rw [Weave.price,←Equiv.sum_comp (Equiv.addLeft 𝑺) (fun i =>
    ∑ p, Weave.toll 𝑺 (Loom.tariff w) i p * deposit w b Z f i p ^ 2),norm,←mul_div_assoc,
    mul_sum,mul_sum,Finset.sum_div]
  apply sum_le_sum
  intro j _
  rw [show Equiv.addLeft 𝑺 j = 𝑺+j from rfl]
  have hv := volume_pos L
  have hr := radius_pos s₀.width j
  exact (mul_le_mul_of_nonneg_left (s₀.single f j)
    (by positivity : 0 ≤ 6*𝑽^2)).trans_eq (by field_simp; ring)

end Loom
end Moat
