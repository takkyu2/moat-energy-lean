module

public import Moat.FacetPower

/-! # Power concentration and simultaneous small volume for four axial tips
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Facet

open Moat.Chords Moat.Side Moat.Window Moat.Spectral Moat.Localized Moat.Dual
variable {L : ℕ} [NeZero L] {k l q P : Site L} {t σ d u v D p : ℝ}
variable {N : ℕ} {ψ : Wave (Site L)} {rep : Repulsion} {Z Y S T R B : Finset (Site L)}
    {a b e r h : ℝ}
local notation "𝑉" => volume L
set_option exponentiation.threshold 6000
variable {x : ℝ} {j : ℕ}

def tips (L : ℕ) [NeZero L] (x : ℝ) := edges L (16*(x^404)^2) (x^1198)

theorem tips_card (hx : 0 < x) (hx' : x ≤ 1/10^100) (hL : 10^11 ≤ x^1198*L) :
    ((tips L x).card:ℝ) ≤ x^1601*𝑉 := by
  have hv := volume_pos L
  have hf := powers hx hx'
  have hb := hf.scales (by norm_num : (1:ℝ)^2=1)
  have hh := hf.ha'.trans hf.ab
  have he := edges_card (δ:=16*(x^404)^2)
    (by nlinarith only [hb.hd,hb.hd']) hf.hh
    (by linarith [hb.limit]) (by linarith [hb.small,hb.hb])
    (by linarith : 1 ≤ x^1198*L)
  rw [show √(16*(x^404)^2) = 4*x^404 by
    rw [show 16*(x^404)^2 = (4*x^404)^2 by ring,sqrt_sq (by positivity)]] at he
  refine he.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hx' (show 0 ≤ x^1601*𝑉 by positivity),
    show 0 ≤ x^1601*𝑉 by positivity]

theorem power_concentration (hψ : State .hard N ψ)
    (hx : 0 < x) (hx' : x ≤ 1/10^100) (hL : 10^11 ≤ x^1198*L)
    (hN : (N:ℝ) ≤ 2*x^1600*𝑉) (hE : kinetic ψ ≤ x^4000*𝑉) :
    (N:ℝ) ≤ occ ψ (tips L x) + x^1601*𝑉 := by
  have hv := volume_pos L
  have hf := powers hx hx'
  have hu : x ≤ 1 := by linarith
  have hm : 2*x^402 ≤ 1 := by
    linarith only [hx',pow_le_of_le_one hx.le hu (by decide : 402 ≠ 0)]
  have hn : (N:ℝ) ≤ x^1198*𝑉 := hN.trans (by
    linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ x^1198*𝑉 by positivity)])
  obtain ⟨j,hj,hj',_⟩ := Spiral.reach hf.hh (pow_le_one₀ hx.le hu)
  exact (concentration hf hψ hL hn j hj hj').trans
    (add_le_add le_rfl (escape_power hx hx' hN hE hj'))

theorem depleted (hψ : State .hard N ψ)
    (hx : 0 < x) (hx' : x ≤ 1/10^100) (hL : 10^11 ≤ x^1198*L)
    (hN : (N:ℝ) ≤ 2*x^1600*𝑉) (hE : kinetic ψ ≤ x^4000*𝑉) :
    occ ψ (univ \ tips L x) ≤ x^1601*𝑉 := by
  have hh := power_concentration hψ hx hx' hL hN hE
  have he := mode_mass hψ
  rw [←sum_sdiff (subset_univ (tips L x))] at he
  unfold occ at hh ⊢
  linarith only [hh,he]

end Facet
end Moat
