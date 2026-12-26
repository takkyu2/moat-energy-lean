module

public import Moat.CressPrice

/-! # The two factors in an exchange share one Fourier mode and one axis
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tulip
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

theorem empty (hz : ∀ o, fourier (Y o) ζ = 0) (p w n : ℝ) (v : Site L) :
    Flax.model p w n Y (ζ-v) v = 0 := by
  by_contra hn
  obtain ⟨_,o,h⟩ := Flax.live hn
  rw [sub_add_cancel] at h
  exact h (hz o)

theorem one (hs : Active θ w Y) (hw : w ≤ 1/4) (ht : θ ≤ 1/8)
    (ho : fourier (Y o) ζ ≠ 0) (p n : ℝ) (v : Site L) :
    Flax.model p w n Y (ζ-v) v =
      ((4*n:ℝ):ℂ)⁻¹ • (Cress.weight p w o v:ℂ) • fourier (Y o) ζ := by
  rw [Flax.model,Cress.weight]
  split
  · rw [sub_add_cancel,Lagoon.combine,sum_eq_single o]
    · intro i _ hi
      rw [alone hs hw ht ho i hi,smul_zero]
    simp
  simp

theorem norm (hs : Active θ w Y) (hw : w ≤ 1/4) (ht : θ ≤ 1/8)
    (ho : fourier (Y o) ζ ≠ 0) (hp : 0 < p) (hn : 0 < n) (v : Site L) :
    ‖𝑹 (ζ-v) v‖ = (4*n)⁻¹*(𝑾 o v*‖fourier (Y o) ζ‖) := by
  rw [one hs hw ht ho,norm_smul,norm_smul,norm_inv,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (weight_pos hp ..),abs_of_pos (by positivity)]

theorem product (hs : Active θ w Y) (hw : w ≤ 1/4) (ht : θ ≤ 1/8)
    (hp : 0 < p) (hn : 0 < n) (ζ v k : Site L) :
    ‖𝑹 (ζ-v) v‖*‖𝑹 (ζ-k) k‖ =
      ∑ o, 1/(4*n)^2*(𝑾 o v*𝑾 o k*‖fourier (Y o) ζ‖^2) := by
  by_cases h : ∃ o, fourier (Y o) ζ ≠ 0
  · obtain ⟨o,ho⟩ := h
    rw [sum_eq_single o]
    · rw [norm hs hw ht ho hp hn,norm hs hw ht ho hp hn]
      ring
    · intro i _ hi
      simp [alone hs hw ht ho i hi]
    simp
  push Not at h
  simp [empty h,h]

theorem square (hs : Active θ w Y) (hw : w ≤ 1/4) (ht : θ ≤ 1/8)
    (hp : 0 < p) (hn : 0 < n) (ζ v : Site L) :
    ‖𝑹 (ζ-v) v‖^2 = ∑ o, 1/(4*n)^2*(𝑾 o v^2*‖fourier (Y o) ζ‖^2) := by
  simpa only [sq] using product hs hw ht hp hn ζ v v

end Tulip
end Moat
