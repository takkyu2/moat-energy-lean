module

public import Moat.TripleGap

/-! # Hard and finite repulsion versions of the quadratic trial energy
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace TripleSquare
open Moat.Duet
variable {L : ℕ} [NeZero L] {Q p q : Site L} {f d y z : Site L → ℝ}
    {t v u : ℝ} {U T : Kernel L}
local notation "𝑽" => volume L
def dispersion (z : Site L → ℝ) (p : Site L) := Duet.band p^2+z p
local notation "𝑫" => dispersion z
local notation "𝑻" => dual Q 𝑫 y
omit [NeZero L] in
theorem dispersion_nonneg (hz : ∀ p, 0 ≤ z p) (p : Site L) : 0 ≤ dispersion z p :=
  add_nonneg (sq_nonneg _) (hz _)

theorem energy (hu : Full Q U) (f z : Site L → ℝ) :
    expense Q f U + weight Q z U = first (push f)+weight Q (dispersion z) U := by
  have hh : dispersion z = (fun k => Duet.band k^2)+z := rfl
  rw [hh,split,kinetic_eq hu,expense,level,add_assoc]

theorem contact_sign (hv : 0 < v) (y z : Site L → ℝ) :
    pairing y z = -v/2*first z-first y/(2*v)+v/2*first (z+v⁻¹ • y) := by
  have hs := soft hv y z
  rw [neg_div] at hs
  linarith only [hs]

/-- Keeping a finite onsite penalty puts a *negative* inverse-coupling term
in the dual energy. The remaining square is centered at a nonzero row. -/
theorem finite (hv : 0 < v) (hz : ∀ p, 0 ≤ z p) (hy : ∀ p, 𝑫 p = 0 → y p = 0)
    (hu : Full Q U) (f : Site L → ℝ) (t : ℝ) :
    expense Q f U + weight Q z U + v/2*first (Duet.residual t f U) =
      first (push f)+2*t*pairing y f - (dualCost Q 𝑫 y + first y/(2*v)) +
      weight Q 𝑫 (U-𝑻) + v/2*first (Duet.residual t f U + v⁻¹ • y) := by
  rw [energy hu,mf5 (dispersion_nonneg hz) hy hu f t,contact_sign hv y (Duet.residual t f U)]
  ring

theorem hard (hz : ∀ p, 0 ≤ z p) (hy : ∀ p, 𝑫 p = 0 → y p = 0)
    (hu : Full Q U) (f : Site L → ℝ) (t : ℝ) :
    expense Q f U + weight Q z U =
      first (push f)+2*t*pairing y f - dualCost Q 𝑫 y +
      weight Q 𝑫 (U-𝑻) + pairing y (Duet.residual t f U) := by
  rw [energy hu,mf5 (dispersion_nonneg hz) hy hu f t]
  ring

theorem first_ge (y : Site L → ℝ) : 0 ≤ first y :=
  mul_nonneg (volume_pos _).le (sum_nonneg fun _ _ => sq_nonneg _)

theorem pairing_le (hv : 0 < v) (y z : Site L → ℝ) :
    pairing y z ≤ first y/(2*v)+v/2*first z := by
  have he : pairing y (-z) = -pairing y z := by simp [pairing,mul_neg]
  have hf : first (-z) = first z := by simp [first]
  have hs := soft hv y (-z)
  rw [he,hf,neg_div] at hs
  linarith only [hs,mul_nonneg (by positivity : 0 ≤ v/2) (first_ge (-z+v⁻¹ • y))]

end TripleSquare
end Moat
