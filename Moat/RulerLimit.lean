module

public import Moat.RulerBulk
public import Moat.RulerGrowth

/-! # A double logarithm with bounded additive loss for every fixed repulsion
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ruler
variable {L N : ℕ} {a x y : ℝ}
local notation "𝑰" => Contour.phaseI
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝜀" => (32*𝒆+y^(-4:ℤ))
local notation "𝒏" => x^1600
local notation "𝒘" => (x^800/y)
local notation "𝑹" => (𝒏*volume L)
local notation "𝒦" => (𝑰/2+buffer a/y^2)
set_option exponentiation.threshold 6000
open Moat.Truncated
variable {u : Repulsion}
local notation "𝜇" => lossPrice u
local notation "𝑷" => parameter u
open Moat.Dilute

theorem eventual_data (u : Repulsion) :
    ∀ᶠ y : ℝ in atTop, 10^200 ≤ y ∧ ample (comparison u) y ∧
      1/y ≤ lossPrice u ∧ 1+9*parameter u ≤ 𝑰*y := by
  filter_upwards [eventually_ge_atTop (10^200:ℝ),ample_eventually (comparison_pos u),
    spans_eventually (lossPrice_pos u),Ascent.eventually_price (a:=1+9*parameter u)
      Contour.phaseI_pos] with y h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃.1,h₄⟩

theorem corrected (u : Repulsion) :
    ∀ᶠ n in 𝓝[>] (0:ℝ), E₀ n/(𝑰+reserve (comparison u)/twiceLog n) ≤ reduced u n := by
  have ht : Tendsto (fun n => √(twiceLog n)) (𝓝[>] (0:ℝ)) atTop :=
    tendsto_sqrt_atTop.comp twice_top
  filter_upwards [small,ht.eventually (eventual_data u)] with n hn hy
  obtain ⟨x,hx,rfl⟩ := root_exists hn.1
  obtain ⟨hd,hc,hμ,hu⟩ := hy
  have hl := hn.2.2
  have hs := twice_pos hl
  have hp := sqrt_pos.mpr hs
  have hh := sq_sqrt hs.le
  obtain ⟨he,hx'⟩ := separated hx hd hl hh
  have hb := bulk hx hd he hc hμ hu hx' (close_log hx hp hl hh)
  rw [scale_id hx hp hh]
  unfold aim divisor at hb
  rw [hh] at hb
  exact hb

theorem lower (u : Repulsion) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in 𝓝[>] (0:ℝ),
      E₀ n/(𝑰+C/twiceLog n) ≤ reduced u n :=
  ⟨reserve (comparison u),reserve_pos (comparison_pos u).le,corrected u⟩

end Ruler
end Moat
