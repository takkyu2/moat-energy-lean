module

public import Moat.ChestnutLimit
public import Moat.FloretCanonical

/-! # Choose the truncation and angular tolerances after fixing both trial profiles
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Caraway

open Contour Dilute Ruler Canopy
variable {a ξ τ ε d q K K' ρ C R δ t : ℝ} {u : Repulsion} {φ : Momentum → ℝ}
    {β : Transfer.Point → ℝ}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
local notation "𝑷" => Truncated.parameter u
set_option exponentiation.threshold 6000
set_option maxHeartbeats 3000000

def coefficient (φ : Momentum → ℝ) (β : Transfer.Point → ℝ) (u : Repulsion) :=
  -(LZ.B₁ + Transfer.charge φ β + 24*π*Contour.phaseI*u.inverse)/Contour.phaseI^2

theorem zero_level (u : Repulsion) :
    Chestnut.level (Lilac.addition (Truncated.parameter u) 0) (Mallow.limit φ β+0) =
      coefficient φ β u := by
  unfold Chestnut.level Lilac.addition Truncated.parameter Mallow.limit coefficient
  ring

theorem pick (hk : K < coefficient φ β u) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 ∧
      K < Chestnut.level (Lilac.addition (𝑷+ξ) ξ) (Mallow.limit φ β+ξ) := by
  have hc : Continuous (fun ξ : ℝ =>
      Chestnut.level (Lilac.addition (𝑷+ξ) ξ) (Mallow.limit φ β+ξ)) := by
    unfold Chestnut.level Lilac.addition
    fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  exact ((show ∀ᶠ ξ in 𝓵, 0 < ξ from self_mem_nhdsWithin).and
    ((show ∀ᶠ ξ in 𝓵, ξ ≤ 1 from mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)).and
    (ht.eventually (lt_mem_nhds (by rw [show 𝑷+(0:ℝ) = 𝑷 by ring,zero_level];exact hk))))).exists

end Caraway
end Moat
