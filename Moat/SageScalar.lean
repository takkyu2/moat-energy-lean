module

public import Moat.HyssopResult
public import Moat.TulipResult

/-! # Real polarization for a single surviving axis
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sage
open Moat.Chords Moat.Shear Moat.Spectral Moat.Loam Moat.Wren Moat.Flax
open Moat.Cress Moat.Ribbon
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v P ζ k l : Site L} {o : Bool} {p w n e r t a b ε θ H α B σ : ℝ}
    {U : Site L → Site L → E} {Y : Bool → Site L → E} {z : Quill.Size}
local notation "𝑉" => volume L
local notation "𝑶" => Loam.cut p w
local notation "𝑾" => Cress.weight p w
local notation "𝑴" => (∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)
local notation "𝑹" => Flax.model p w n Y


open Moat.Hyssop Moat.Tulip
variable {φ : Momentum → ℝ} {C x : ℝ} {j q : Site L} {i : Bool}
local notation "𝑰" => Hyssop.ideal w n φ Y
local notation "𝒅" => Hyssop.weight w φ
local notation "𝒑" => PairLog.propagator σ
set_option maxHeartbeats 500000

def change (d b : ℝ) := d^2+4*d*b

theorem endpoint (hs : Active θ w Y) (hw : w ≤ 1/4) (ht : θ ≤ 1/8)
    (ho : fourier (Y o) ζ ≠ 0) (n : ℝ) (φ : Momentum → ℝ) (v : Site L) :
    Hyssop.ideal w n φ Y (ζ-v) v =
      ((4*n:ℝ):ℂ)⁻¹ • (Hyssop.weight w φ (ζ-v) ζ o:ℂ) • fourier (Y o) ζ := by
  rw [Hyssop.ideal,sub_add_cancel,Lagoon.combine,sum_eq_single o]
  · intro i _ hi
    rw [alone hs hw ht ho i hi,smul_zero]
  simp

theorem axis (hs : Active θ w Y) (hw : w ≤ 1/4) (ht : θ ≤ 1/8)
    (p n : ℝ) (φ : Momentum → ℝ) (ζ v k : Site L) :
    ‖Hyssop.ideal w n φ Y (ζ-v) v‖^2 +
      4*(⟪Hyssop.ideal w n φ Y (ζ-v) v,Flax.model p w n Y (ζ-k) k⟫_ℂ).re =
      ∑ o, 1/(4*n)^2*(change (Hyssop.weight w φ (ζ-v) ζ o) (Cress.weight p w o k)*
        ‖fourier (Y o) ζ‖^2) := by
  by_cases h : ∃ o, fourier (Y o) ζ ≠ 0
  · obtain ⟨o,ho⟩ := h
    rw [sum_eq_single o]
    · rw [endpoint hs hw ht ho,Tulip.one hs hw ht ho]
      simp only [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,mul_pow,inv_pow,sq_abs,
        inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,←Complex.ofReal_inv,
        Complex.conj_ofReal,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re,
        RCLike.ofReal_eq_complex_ofReal,change]
      ring
    · intro i _ hi
      simp [alone hs hw ht ho i hi]
    simp
  push Not at h
  simp [Hyssop.ideal,Lagoon.combine,h]

end Sage
end Moat
