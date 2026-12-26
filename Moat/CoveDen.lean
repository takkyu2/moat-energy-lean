module

public import Moat.CoveMotion

/-! # Compare the translated and fixed denominators before removing the angular cut
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cove
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ribbon Moat.Tiles
open Moat.Fiber Moat.Offset Moat.Drift
variable {L : ℕ} [NeZero L] {v P ζ j k l : Site L} {o i : Bool}
    {x p w n e r t a b ε θ H α B σ : ℝ}
local notation "𝑉" => volume L
local notation "𝑶" => Loam.cut p w
local notation "𝑺" => Duet.tip L
local notation "𝒖" => other v j
local notation "𝑮" => PairLog.sumSq (other v j) (ζ+j) v
set_option exponentiation.threshold 5000

def factor (x p ε : ℝ) := (1+(ε/p^6+x^320))^2

theorem scalar (ha : 0 ≤ a) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hd : b ≤ t) (hh : a ≤ b+e*t) :
    a^2-b^2 ≤ ((1+e)^2-1)*t^2 := by
  have hu := pow_le_pow_left₀ ha hh 2
  linarith only [hu,mul_le_mul_of_nonneg_right hd (mul_nonneg he ht)]

theorem denominator (hL : 4 ∣ L) (h : Scale x L (p^6) (1/p) w)
    (hp : 0 < p) (he : 0 ≤ ε) (he' : ε ≤ p^6)
    (hj : jac false ζ ≤ x^360) (hd : ‖land ζ-LZ.Q‖ ≤ x^350) (hz : height ζ ≤ ε*w)
    (hv : 𝑶 v) (hk : 𝑶 𝒖) :
    PairLog.sumSq 𝒖 (𝑺+j) v ≤ factor x p ε*𝑮 := by
  have hx := h.pos
  have hw := h.width
  have hn : 0 ≤ 𝑮 := by unfold PairLog.sumSq;positivity
  have ht := Real.sqrt_nonneg 𝑮
  have hr : height (ζ+j) ≤ √𝑮 := by
    refine le_of_sq_le_sq ?_ ht
    rw [sq_sqrt hn,PairLog.sumSq]
    linarith only [sq_nonneg (height 𝒖),sq_nonneg (height v)]
  have hu : height 𝒖 ≤ √𝑮 := by
    refine le_of_sq_le_sq ?_ ht
    rw [sq_sqrt hn,PairLog.sumSq]
    linarith only [sq_nonneg (height (ζ+j)),sq_nonneg (height v)]
  have hm : height v ≤ √𝑮 := by
    refine le_of_sq_le_sq ?_ ht
    rw [sq_sqrt hn,PairLog.sumSq]
    exact le_add_of_nonneg_left (by positivity)
  have hh := hz.trans ((mul_le_mul_of_nonneg_right he' hw.le).trans (hv.2.trans hm))
  have hi := motion hL h.toSmall hj (h.inner.trans (hv.1.1 false)) (h.inner.trans (hk.1.1 false))
    hh hm hu hr hd
  have hd' := mul_le_mul_of_nonneg_left (hv.2.trans hm) (by positivity : 0 ≤ ε/p^6)
  rw [←mul_assoc,div_mul_cancel₀ _ (by positivity : p^6 ≠ 0)] at hd'
  have hs := scalar (height_nonneg (𝑺+j))
    (by positivity : 0 ≤ ε/p^6+x^320) ht hr (by rw [add_mul];linarith only [hi,hz,hd'])
  rw [sq_sqrt hn] at hs
  unfold factor
  unfold PairLog.sumSq at hs ⊢
  linarith only [hs]

theorem inverse (hL : 4 ∣ L) (h : Scale x L (p^6) (1/p) w)
    (hp : 0 < p) (he : 0 ≤ ε) (he' : ε ≤ p^6)
    (hj : jac false ζ ≤ x^360) (hd : ‖land ζ-LZ.Q‖ ≤ x^350) (hz : height ζ ≤ ε*w)
    (hv : 𝑶 v) (hk : 𝑶 𝒖) (σ : ℝ) :
    PairLog.propagator σ 𝒖 (ζ+j) v ≤ factor x p ε / PairLog.sumSq 𝒖 (𝑺+j) v := by
  have hw := h.width
  have hh := (by positivity : 0 < p^6*w).trans_le hv.2
  have h₁ : 0 < PairLog.sumSq 𝒖 (𝑺+j) v := by unfold PairLog.sumSq;positivity
  have h₂ : 0 < 𝑮 := by unfold PairLog.sumSq;positivity
  have h₃ := denominator hL h hp he he' hj hd hz hv hk
  rw [PairLog.propagator,←one_div,div_le_div_iff₀ (by positivity) h₁,one_mul]
  exact h₃.trans (mul_le_mul_of_nonneg_left (le_max_right ..) (sq_nonneg _))

end Cove
end Moat
