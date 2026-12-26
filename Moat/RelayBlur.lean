module

public import Moat.RelayFuel

/-! # The pair weight is evaluated at the output momentum even after averaging
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Relay
open Moat.Mirror
variable {X I : Type} [Fintype X] [Fintype I] [Nonempty I] {r : ℝ}

open Moat.Chords Moat.Spectral
variable {L : ℕ} [NeZero L] {J K : Type} [Fintype J] [Fintype K] {i : I}
    {δ a b d D M : ℝ} {f : Site L → ℝ} {ψ : Wave (Site L)}
    {U : Site L → J → ℝ} {T : Site L → J → Op I (Site L)}
    {V : Site L → K → Op I (Site L)}


open Moat.Trio
variable {Z : Finset (Site L)}

omit [NeZero L] in
theorem smooth_bound (hz : 0 < (Z.card:ℝ))
    (h : ∀ P, ∑ j, U P j^2 ≤ a) (P : Site L) :
    ∑ j, smooth Z U P j ^ 2 ≤ a := by
  have he : Lens.span (row U) a := fun p => by simpa only [row,Fintype.sum_unique] using h p
  simpa only [Trio.smooth,Fintype.sum_unique] using he.blurred hz P

theorem weighted (hz : 0 < (Z.card:ℝ))
    (h : ∀ P, ∀ z ∈ Z, pairSum δ P * ∑ j, U (P+z) j^2 ≤ D) (P : Site L) :
    pairSum δ P * ∑ j, smooth Z U P j ^ 2 ≤ D := by
  have hp : 0 ≤ pairSum δ P := by
    rw [pairSum]
    exact div_nonneg (sum_nonneg fun _ _ => by rw [Trio.inverse]; positivity) (volume_pos L).le
  simp only [Trio.smooth,Lens.blur,row,div_pow,←sum_div]
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    Lens.linear_CS Z (fun z => U (P+z) j)) hp).trans ?_
  rw [←mul_sum,mul_left_comm,sum_comm,mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun z hz => h P z hz) hz.le).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

end Relay
end Moat
