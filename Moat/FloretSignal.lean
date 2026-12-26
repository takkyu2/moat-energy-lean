module

public import Moat.MallowChoose
public import Moat.ChestnutClock
public import Moat.JadeBulk

/-! # Arbitrarily accurate signal and occupation estimates at a fixed test profile
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Floret
open Contour Dilute Ruler Canopy
variable {a ξ τ ε d q K K' ρ C R δ t : ℝ} {u : Repulsion} {φ : Momentum → ℝ}
    {β : Transfer.Point → ℝ}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
local notation "𝑷" => Truncated.parameter u
set_option exponentiation.threshold 6000
set_option maxHeartbeats 3000000

theorem signal (C : ℝ) (he : 0 < ε) :
    ∀ᶠ τ in 𝓵, 0 < τ ∧ τ ≤ 1/10^5 ∧ 37*τ ≤ ε ∧ (Onyx.tolerance+10^15)*τ ≤ ε ∧
      Wren.factor C*τ^2 ≤ ε ∧ 2*(Holly.price*τ^2) ≤ ε/2 := by
  have h : Tendsto (fun t : ℝ => t) 𝓵 (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hm (c : ℝ) : Tendsto (fun t : ℝ => c*t) 𝓵 (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul c
  have hd : Tendsto (fun t : ℝ => Wren.factor C*t^2) 𝓵 (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero] using (h.pow 2).const_mul (Wren.factor C)
  have hi : Tendsto (fun t : ℝ => 2*(Holly.price*t^2)) 𝓵 (𝓝 0) := by
    simpa using ((h.pow 2).const_mul Holly.price).const_mul 2
  filter_upwards [self_mem_nhdsWithin, h.eventually_le_const (by norm_num : (0:ℝ) < 1/10^5),
    (hm 37).eventually_le_const he,(hm (Onyx.tolerance+10^15)).eventually_le_const he,hd.eventually_le_const he,
    hi.eventually_le_const (show 0 < ε/2 by positivity)]
    with t ht h₀ h₁ h₂ h₃ h₄
  exact ⟨ht,h₀,h₁,h₂,h₃,h₄⟩




theorem fine (u : Repulsion) (K' : ℝ) (ht : 0 < t) :
    ∀ᶠ y : ℝ in atTop, y^(-8:ℤ) ≤ t^3 ∧
      Laurel.error (Ruler.comparison u) (Jade.ceiling K' y) y ≤ t^10 ∧
      80*Laurel.error (Ruler.comparison u) (Jade.ceiling K' y) y ≤ 𝑰*t^3 := by
  have hv : Tendsto (fun y : ℝ => y^(-8:ℤ)) atTop (𝓝 0) := by
    simpa only [id_eq,zpow_neg,zpow_ofNat,Pi.inv_apply,inv_pow,zero_pow (by decide : 8 ≠ 0)] using
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).inv_tendsto_atTop.pow 8
  have hh := Laurel.limit tendsto_id (Jade.tend K') (Ruler.comparison u)
  have hp := Contour.phaseI_pos
  filter_upwards [hv.eventually (ge_mem_nhds (pow_pos ht 3)),
    hh.eventually (ge_mem_nhds (pow_pos ht 10)),
    (hh.const_mul 80).eventually (ge_mem_nhds (by rw [mul_zero]; positivity : 80*0 < 𝑰*t^3))]
    with y h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩

theorem common (hφ : LZ.Profile φ) (hβ : Transfer.Admissible β) :
    ∃ C, Offset.Tame C φ ∧ Dill.Tame C β := by
  obtain ⟨C,hC⟩ := Offset.tame hφ
  obtain ⟨D,hD⟩ := Dill.tame hβ
  exact ⟨max C D,hC.mono (le_max_left ..),hD.mono (le_max_right ..)⟩

end Floret
end Moat
