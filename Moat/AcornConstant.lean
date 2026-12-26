module

public import Moat.AcornLimit

/-! # Remove the two positive regularizers in the bare bound
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Acorn
open Contour Dilute Ruler Canopy
variable {a ξ τ ε d q K K' ρ : ℝ} {u : Repulsion}
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)
local notation "𝑷" => Truncated.parameter u
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1000000

def coefficient (u : Repulsion) :=
  -(LZ.B₁ + Transfer.charge 0 0 + 24*π*Contour.phaseI*u.inverse)/Contour.phaseI^2

theorem zero_level (u : Repulsion) :
    level (Truncated.parameter u) 0 = coefficient u := by
  unfold level Lilac.addition Truncated.parameter Lupin.limit coefficient
  ring

theorem pick (hk : K < coefficient u) :
    ∃ ξ : ℝ, 0 < ξ ∧ K < level (𝑷+ξ) ξ := by
  have hc : Continuous (fun ξ : ℝ => level (𝑷+ξ) ξ) := by
    unfold level Lilac.addition
    fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  exact ((show ∀ᶠ ξ in 𝓵, 0 < ξ from self_mem_nhdsWithin).and
    (ht.eventually (lt_mem_nhds (by simpa only [add_zero,zero_level] using hk)))).exists

end Acorn
end Moat
