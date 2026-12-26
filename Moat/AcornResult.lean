module

public import Moat.AcornResidual
public import Moat.AcornAdditive

/-! # An explicit two-sided interval for the bounded remainder
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour Dilute
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)

def bareConstant (u : Repulsion) :=
  2*(LZ.B₁+Transfer.charge 0 0)/Contour.phaseI + 48*π*u.inverse

theorem bare_eq (u : Repulsion) :
    -(𝑰*Acorn.coefficient u)*2 = bareConstant u := by
  have hi := phaseI_pos
  rw [Acorn.coefficient,bareConstant]
  field_simp; ring

theorem bare_residual_ceiling (u : Repulsion) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in 𝓵, ∀ γ : ℝ, 0 < γ → residual γ u n ≤ bareConstant u+ε := by
  have hi := phaseI_pos
  have hh := bare_additive_lower u (sub_lt_self (Acorn.coefficient u)
    (show 0 < ε/(4*𝑰) by positivity))
  apply Acorn.ceiling_of u hh
  rw [←bare_eq]
  field_simp
  linarith only [hε]

theorem constant_interval (u : Repulsion) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in 𝓵, ∀ γ : ℝ, 0 < γ →
      Bstar u-ε ≤ residual γ u n ∧ residual γ u n ≤ bareConstant u+ε := by
  filter_upwards [sharp_residual_floor u hε,bare_residual_ceiling u hε] with n h₁ h₂
  exact fun γ hγ => ⟨h₁ γ hγ,h₂ γ hγ⟩

end Moat
