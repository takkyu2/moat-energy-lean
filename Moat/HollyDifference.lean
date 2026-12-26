module

public import Moat.HollyRestore

/-! # Stability of axial synthesis in the physical input norm
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Holly
open Moat.Flux Moat.Axial Moat.Mirror Moat.Skein
variable {L : ℕ} [NeZero L] {X I : Type} [Fintype X] [Fintype I]
    {Z : Finset (Site L)} {r : ℝ}
local notation "𝑱" => Bool × Label L
local notation "𝑿" => Wave X
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]


local notation "𝑺" => Wave (Space I (Site L))

theorem difference (h : Pane.Frame r Z) (d a : ℝ)
    (V : Site L → Bool × Label L → Op I (Site L)) (ψ : Wave (Site L))
    (T : Input L (Bool × Label L) 𝑺) (Y : Bool → Site L → 𝑺) :
    mismatch a Z T Y ≤ 2*((2*a)^2*raw (T-incoming d V ψ) +
      ∑ o, Maple.residual Z (Onyx.line d a V ψ o) (Y o)) := by
  refine (contraction h ..).trans ?_
  rw [← mass,← Lagoon.excess_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun ζ _ => ?_
  rw [mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun j _ => ?_
  have he : modes (T-incoming d V ψ) ζ j =
      modes T ζ j - modes (incoming d V ψ) ζ j := by
    simp only [modes,fourier,Pi.sub_apply,smul_sub,sum_sub_distrib]
  have hu := Coral.sq_add (((2*a:ℝ):ℂ) • modes (T-incoming d V ψ) ζ j)
    (Lagoon.excess d a Z Y V ψ ζ j)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at hu
  unfold Lagoon.excess at *
  rw [he,smul_sub,sub_add_sub_cancel] at hu
  rwa [he]

end Holly
end Moat
