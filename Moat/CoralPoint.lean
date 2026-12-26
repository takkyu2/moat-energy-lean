module

public import Moat.CoralMove
public import Moat.CoralMix

/-! # A pointwise lower bound for the projected kinetic loss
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


open Moat.Fiber Moat.Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : Skein.Input L Bool E} {μ σ : Site L → ℝ} {H : Bool → Site L → ℝ}

theorem price_le (hw : 0 < w) (hk : 1 ≤ rad w k) (hkp : rad w k ≤ rad w p)
    (H : Bool → Site L → ℝ) (T : Skein.Input L Bool E) :
    ‖∑ i, (coeff w H k p i:ℂ) • slice T (k+p) i‖^2 ≤ 3*w^2*toll w H T k p := by
  have hp : 0 < rad w p := by linarith
  have hh : Hazel.den w (𝒈 k) (𝒈 p) ≤ 3*w^2*(rad w p)^2 := by
    rw [Hazel.den,unscale hw k,unscale hw p,mul_pow,mul_pow,neg_sq]
    have h₀ := pow_le_pow_left₀ (by norm_num) (hk.trans hkp) 2
    have h₁ := pow_le_pow_left₀ (by linarith) hkp 2
    linarith only [mul_le_mul_of_nonneg_left h₀ (sq_nonneg w),
      mul_le_mul_of_nonneg_left h₁ (sq_nonneg w)]
  have h₁ : 0 < Hazel.den w (𝒈 k) (𝒈 p) := by unfold Hazel.den;positivity
  rw [toll,moved hw hp H T k,mul_norm_sq,←mul_div_assoc,le_div_iff₀ h₁,←mul_assoc,
    mul_comm _ (Hazel.den _ _ _)]
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

theorem point (z : Zone w η α B) (hm : Clouded μ η w)
    (hk : k ∈ arc P η w) (hP : δ*w ≤ gap P 0) (hd : 0 < δ) (hd' : δ ≤ 1)
    (T : Skein.Input L Bool E) :
    δ^2*‖∑ i, slice T P i‖^2 ≤
      (3*10^9)*w^2*toll w (Stem.mean μ (Tariff.low α B w)) T k (P-k) +
      10^16*η^2*(∑ i, ‖slice T P i‖^2) := by
  obtain ⟨_,hx,hx',hp,_⟩ := range z hk hP
  refine (mix hd (spread_le hx hx' hp hd hd') _ (close z hm hk hP hd) _).trans ?_
  have hi := price_le z.hw hx (show rad w k ≤ rad w (P-k) by linarith only [hp,hd])
    (Stem.mean μ (Tariff.low α B w)) T
  rw [add_sub_cancel] at hi
  exact add_le_add (by linarith only [hi]) le_rfl

end Coral
end Moat
