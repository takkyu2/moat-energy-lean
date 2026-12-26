module

public import Moat.OrbitEstimate
public import Moat.AscentMesh

/-! # A volume-uniform logarithmic saving for the high normal term
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Orbit
open Moat.Trio Moat.Mirror Moat.Spectral
variable {L : ℕ} [NeZero L] {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {U : Site L → J → ℝ} {T : Site L → J → Mirror.Op I (Site L)}
    {Z : Finset (Site L)} {ψ : Wave (Site L)} {ρ B f : Site L → ℝ}
    {r s d a b A M D δ : ℝ}

variable {K : Type} [Fintype K] {m n : K → Site L → ℝ} {c : K → ℝ}

variable {W : K → K → ℝ}

open Chords
variable {R : ℝ}

open Ascent Filter Topology
variable {x z C ε : ℝ}


def highError (C R A : ℝ) := 6528 * R^2 * A * C^5

theorem scaled (s : Zone x z) (hC : 0 < C)
    (hz : volume L / Z.card ≤ C * z^12 / x^4)
    (hk : (Fintype.card K:ℝ) ≤ C*z^5)
    (hD : 0 ≤ D) (hd : D ≤ C*z^4)
    (ha : 0 ≤ A) (hM : 0 ≤ M) (hm : M ≤ C*z^10/x^2)
    (he : kinetic ψ ≤ C * x^10/z^2 * volume L) (R : ℝ) :
    width x z * (Fintype.card K * overhead Z (Ascent.inner x z) (Ascent.inner x z) R D A M ψ)
      ≤ highError C R A / z^39 * volume L := by
  have hx := s.pos
  have hv := volume_pos L
  have hp := s.zpos
  have hn := kinetic_nonneg ψ
  rw [overhead,Ascent.width,Ascent.inner,highError]
  calc
    _ ≤ x^2/z^2 * (C*z^5 *
        (6528 * R^2 * (C*z^4) * (C*z^12/x^4) * A * (C*z^10/x^2) *
        (C*x^10/z^2 * volume L) / (x^2*z^22 * (x^2*z^22)^2))) := by gcongr
    _ = _ := by field_simp

theorem eventually_small (C R A : ℝ) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, highError C R A / z^39 ≤ ε := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_price (a:=highError C R A) hε]
    with z hz he
  rw [div_le_iff₀ (by positivity)]
  exact he.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hz (by decide)) hε.le)

end Orbit
end Moat
