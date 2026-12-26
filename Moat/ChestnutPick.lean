module

public import Moat.ChestnutLimit
public import Moat.PecanResult
public import Moat.HollyResult
public import Moat.WrenCompact

/-! # Simultaneous low-leg tolerances and removal of the kinetic regularizers
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Chestnut
open Contour Dilute Ruler Canopy
variable {a ξ τ ε d q K K' ρ : ℝ} {u : Repulsion}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
local notation "𝑷" => Truncated.parameter u
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1000000

variable {φ : Momentum → ℝ}
theorem choose (C : ℝ) (he : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/10^5 ∧ 37*τ ≤ ε ∧ (Onyx.tolerance+10^15)*τ ≤ ε ∧
      Wren.factor C*τ^2 ≤ ε ∧ 2*(Holly.price*τ^2) ≤ ε/2 := by
  have h : Tendsto (fun t : ℝ => t) 𝓵 (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hm (c : ℝ) : Tendsto (fun t : ℝ => c*t) 𝓵 (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul c
  have hd : Tendsto (fun t : ℝ => Wren.factor C*t^2) 𝓵 (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero] using (h.pow 2).const_mul (Wren.factor C)
  have hi : Tendsto (fun t : ℝ => 2*(Holly.price*t^2)) 𝓵 (𝓝 0) := by
    simpa using ((h.pow 2).const_mul Holly.price).const_mul 2
  apply Eventually.exists (f:=𝓵)
  filter_upwards [self_mem_nhdsWithin, h.eventually_le_const (by norm_num : (0:ℝ) < 1/10^5),
    (hm 37).eventually_le_const he,(hm (Onyx.tolerance+10^15)).eventually_le_const he,hd.eventually_le_const he,
    hi.eventually_le_const (show 0 < ε/2 by positivity)]
    with t ht h₀ h₁ h₂ h₃ h₄
  exact ⟨ht,h₀,h₁,h₂,h₃,h₄⟩



def coefficient (φ : Momentum → ℝ) (u : Repulsion) :=
  -(LZ.B₁ + Transfer.charge φ 0 + 24*π*Contour.phaseI*u.inverse)/Contour.phaseI^2

theorem zero_level (u : Repulsion) :
    level (Lilac.addition (Truncated.parameter u) 0) (Pecan.limit φ+0) = coefficient φ u := by
  unfold level Lilac.addition Truncated.parameter Pecan.limit coefficient
  ring

theorem pick (hk : K < coefficient φ u) :
    ∃ ξ : ℝ, 0 < ξ ∧ K < level (Lilac.addition (𝑷+ξ) ξ) (Pecan.limit φ+ξ) := by
  have hc : Continuous (fun ξ : ℝ => level (Lilac.addition (𝑷+ξ) ξ) (Pecan.limit φ+ξ)) := by
    unfold level Lilac.addition
    fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  exact ((show ∀ᶠ ξ in 𝓵, 0 < ξ from self_mem_nhdsWithin).and
    (ht.eventually (lt_mem_nhds (by rw [show 𝑷+(0:ℝ) = 𝑷 by ring,zero_level]; exact hk)))).exists

end Chestnut
end Moat
