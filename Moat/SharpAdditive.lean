module

public import Moat.QuinceLower
public import Moat.Differences

/-! # The additive expansion, the difference for any two interactions, and MK1
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour Dilute
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)

/-- The two energy bounds agree at the additive scale for each fixed interaction. -/
theorem additive {γ : ℝ} (hγ : 0 < γ) (u : Repulsion) : Spec.Additive γ u := by
  apply additive_of_sharp_lower u hγ
  intro ε hε
  exact (sharp_additive_lower u hε).mono fun _ hn => hn γ hγ

/-- (AF14), including comparison with the hard-core endpoint. -/
theorem af14 {γ : ℝ} (hγ : 0 < γ) (u v : Repulsion) : Spec.AF14 γ u v :=
  af14_of_additive hγ (additive hγ u) (additive hγ v)

/-- (MK1) for the canonical thermodynamic energy. -/
theorem mk1 {γ : ℝ} (hγ : 0 < γ) (u : Repulsion) : Spec.MK1 γ u :=
  mk_of_additive hγ (additive hγ u)

theorem sharp_residual_ceiling (u : Repulsion) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in 𝓵, ∀ γ : ℝ, 0 < γ → residual γ u n ≤ Bstar u+ε := by
  have hi := phaseI_pos
  refine Acorn.ceiling_of u (sharp_additive_lower u (show 0 < ε/(4*𝑰) by positivity)) ?_
  rw [constant_eq]
  field_simp
  linarith only [hε]

theorem sharp_residual (u : Repulsion) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in 𝓵, ∀ γ : ℝ, 0 < γ → |residual γ u n - Bstar u| ≤ ε := by
  filter_upwards [sharp_residual_floor u hε,sharp_residual_ceiling u hε] with n h₁ h₂
  intro γ hγ
  rw [abs_le]
  constructor <;> linarith only [h₁ γ hγ,h₂ γ hγ]

end Moat
