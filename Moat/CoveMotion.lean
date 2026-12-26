module

public import Moat.CoveMixed

/-! # Leverage transversality at the two retained legs to control the common displacement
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

theorem transverse (h : Small x) (hj : jac false ζ ≤ x^360)
    (hv : 4*x ≤ jac false v) (hk : 4*x ≤ jac false 𝒖)
    (hz : height ζ ≤ t) (hm : height v ≤ t) (hn : height 𝒖 ≤ t)
    (hr : height (ζ+j) ≤ t) :
    x*gap j 0 ≤ 8*(Fringe.factor (4*x)*t) := by
  have ht := (height_nonneg _).trans hz
  have ha := h.pos
  have h₀ : x^360 ≤ x := by simpa using h.mono (i:=1) (j:=360)
  have h₁ : jac false ζ ≤ 4*x/4 := by linarith only [h₀,hj]
  have h₂ : 4*x ≤ jac false (-v) := by rw [Sill.jac_neg];exact hv
  have he : ζ + -v = ζ+j+𝒖 := by unfold other;abel
  have h₃ := Fringe.match_pair (by positivity : 0 < 4*x) ht h₁ h₂ hz
    (by rw [Offset.height_neg];exact hm) hr hn
    (by rw [he,gap_zero];positivity)
  rcases h₃ with h₃|h₃
  · have hi := gap_shift (ζ+j) ζ (-ζ)
    rw [show ζ+j + -ζ=j by abel,add_neg_cancel,gap_comm (ζ+j)] at hi
    have hl := mul_le_of_le_one_left (gap_nonneg j 0) h.one
    linarith only [hl,hi,h₃,gap_nonneg (-v) 𝒖,gap_nonneg ζ (ζ+j)]
  have hh := (perturb false ζ 𝒖).1
  rw [gap_comm 𝒖 ζ] at hh
  have hu := mul_le_mul_of_nonneg_left (Fringe.diameter j 0) ha.le
  linarith only [hh,hk,h₃,hu,hj,h₀,ha,gap_nonneg (-v) (ζ+j)]

theorem shrink (h : Small x) (ht : 0 ≤ t)
    (ha : x*a ≤ 8*(Fringe.factor (4*x)*t)) :
    4*x^350*a ≤ x^320*t := by
  have hx := h.pos
  have hh := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4*x^349)
  rw [show 4*x^349*(x*a) = 4*x^350*a by ring,
    show 4*x^349*(8*(Fringe.factor (4*x)*t)) =
      (32*x^349+(2*10^11)*x^347)*t by unfold Fringe.factor;field_simp;ring] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (by linarith only [h.mono (i:=347) (j:=349),h.drop (i:=320) (j:=347) (C:=3*10^11),
      pow_nonneg hx.le 347]) ht)

theorem motion (hL : 4 ∣ L) (h : Small x) (hj : jac false ζ ≤ x^360)
    (hv : 4*x ≤ jac false v) (hk : 4*x ≤ jac false 𝒖)
    (hz : height ζ ≤ t) (hm : height v ≤ t) (hn : height 𝒖 ≤ t)
    (hr : height (ζ+j) ≤ t) (hd : ‖land ζ-LZ.Q‖ ≤ x^350) :
    height (𝑺+j) ≤ height (ζ+j)+height ζ+x^320*t := by
  have h₁ := (mul_le_mul_of_nonneg_right (close hL hd) (gap_nonneg j 0)).trans
    (shrink h ((height_nonneg _).trans hz)
      (transverse h hj hv hk hz hm hn hr))
  have he := translate 𝑺 ζ j
  rw [Offset.tip_height hL] at he
  linarith only [he,h₁]

end Cove
end Moat
