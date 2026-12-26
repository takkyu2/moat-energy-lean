module

public import Moat.SharpAdditive

/-! # The inverse square root form with one vanishing remainder for all positive scales
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

open Contour Dilute
local notation "𝑰" => Contour.phaseI
local notation "𝓵" => 𝓝[>] (0:ℝ)

/-- The error inside the logarithmic denominator is independent of γ. -/
theorem energy_expansion (u : Repulsion) :
    ∃ r : ℝ → ℝ, Tendsto r 𝓵 (𝓝 0) ∧
      ∀ᶠ n in 𝓵, 0 < ell n + log (ell n) + Bstar u + r n ∧
        ∀ γ : ℝ, 0 < γ → energy γ u n =
          γ * n^(5/2:ℝ) / (𝑰 * √(ell n + log (ell n) + Bstar u + r n)) := by
  refine ⟨fun n => residual 1 u n - Bstar u,?_,?_⟩
  · simpa only [sub_self] using ((mk1 zero_lt_one u).2.sub_const (Bstar u))
  filter_upwards [Dilute.small] with n hn
  have he : 0 < reduced u n := by
    simpa only [energy,one_mul] using energy_pos zero_lt_one u hn.1 hn.2.1
  have hi := phaseI_pos
  have hp := hn.1
  have hh : ell n + log (ell n) + Bstar u + (residual 1 u n-Bstar u) =
      (n^(5/2:ℝ)/(𝑰*reduced u n))^2 := by
    rw [residual,energy,one_mul,one_mul]
    ring
  rw [hh,Real.sqrt_sq (by positivity : 0 ≤ n^(5/2:ℝ)/(𝑰*reduced u n))]
  refine ⟨by positivity,?_⟩
  intro γ hγ
  rw [energy]
  field_simp

end Moat
