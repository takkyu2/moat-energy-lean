module

public import Moat.CarawayLower
public import Moat.CanopyResult
public import Moat.AcornResidual

/-! # The full constant for hard-core bosons and a uniform bracket at finite repulsion
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour Dilute
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)

def quartetConstant (u : Repulsion) := 2*LZ.B/𝑰 + 48*π*u.inverse

theorem quartet_residual_ceiling (u : Repulsion) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in 𝓵, ∀ γ : ℝ, 0 < γ → residual γ u n ≤ quartetConstant u+ε := by
  have hi := phaseI_pos
  refine Acorn.ceiling_of u (quartet_additive_lower u
    (show 0 < ε/(4*𝑰) by positivity)) ?_
  unfold quartetConstant quartetCoefficient
  field_simp
  linarith only [mul_pos hε hi]

theorem quartet_interval (u : Repulsion) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in 𝓵, ∀ γ : ℝ, 0 < γ →
      Bstar u - ε ≤ residual γ u n ∧ residual γ u n ≤ quartetConstant u+ε := by
  filter_upwards [sharp_residual_floor u hε,quartet_residual_ceiling u hε] with n h₁ h₂
  exact fun γ hγ => ⟨h₁ γ hγ,h₂ γ hγ⟩

theorem additive_of_sharp_lower (u : Repulsion) {γ : ℝ} (hγ : 0 < γ)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in 𝓵, constantTerm u-ε ≤ additiveCoeff γ u n) :
    Spec.Additive γ u := by
  change Tendsto (additiveCoeff γ u) 𝓵 (𝓝 (constantTerm u))
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [hl _ (half_pos hε),sharp_additive_upper u (half_pos hε)] with n h₁ h₂
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [h₁,h₂ γ hγ,hε]

theorem hard_additive {γ : ℝ} (hγ : 0 < γ) : Spec.Additive γ .hard := by
  apply additive_of_sharp_lower .hard hγ
  intro ε hε
  filter_upwards [quartet_additive_lower .hard hε] with n h
  simpa only [quartetCoefficient,constantTerm,Repulsion.inverse,Repulsion.strength,
    inv_zero,mul_zero,sub_zero,add_zero] using h γ hγ

theorem hard_mk1 {γ : ℝ} (hγ : 0 < γ) : Spec.MK1 γ .hard :=
  mk_of_additive hγ (hard_additive hγ)

end Moat
