module

public import Moat.MirrorTest

/-! # Translated packets in the unused channel, with the exact normal-ordering cost
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace

namespace Mirror
open Color
variable {X I : Type} [Fintype X] [Fintype I] [Nonempty I] {r s t : ℝ}

open Moat.Spectral Moat.Screen
variable {L : ℕ} [NeZero L] {J K : Type} [Fintype J] [Fintype K]
    {ψ : Wave (Site L)}


variable {T : Site L → K → Op I (Site L)} {a b : ℝ}

theorem commute (hr : 1 < r) {A : Op I X} (h : idle r A) (f : X → ℂ) (v : Wave X) :
    lower (freeMode I r f) (A (record I r v)) = A (record I r (lower f v)) := by
  rw [h.free f _,free_lower I hr]

theorem generated (hr : 1 < r) {A : Op I X} (h : idle r A) (f : X → ℂ) (v : Wave X) :
    ‖raise (freeMode I r f) (A (record I r v))‖^2 =
      ‖A (record I r (lower f v))‖^2 + r*weight f * ‖A (record I r v)‖^2 := by
  rw [raise_norm_sq,commute hr h,free_weight I hr]

theorem shifted (hr : 1 < r) (ht : ∀ y k, idle r (T y k))
    (hb : ∀ y w, ∑ k, ‖T y k w‖^2 ≤ b*‖w‖^2) (f : Site L → ℝ) (z : Site L)
    (ψ : Wave (Site L)) :
    (∑ y, ∑ k, ‖lower (freeMode I r (packet f (y+z))) (T y k (record I r ψ))‖^2)
      ≤ b*Spectral.mass ψ f := by
  rw [←packet_mass,←Equiv.sum_comp (Equiv.addRight z) (fun x => ‖lower (packet f x) ψ‖^2),
    mul_sum]
  apply sum_le_sum
  intro y _
  simp only [commute hr (ht _ _)]
  have hh := hb y (record I r (lower (packet f (y+z)) ψ))
  rw [preserve I hr] at hh
  exact hh

theorem position_sum (hr : 1 < r) (ht : ∀ y k, idle r (T y k))
    (hb : ∀ y w, ∑ k, ‖T y k w‖^2 ≤ b*‖w‖^2) (hb' : 0 ≤ b)
    {N : ℕ} {u : Repulsion} (hv : State u N ψ)
    (f : J → Site L → ℝ) (hf : ∀ x, ∑ j, (f j x)^2 ≤ a) (z : Site L) :
    (∑ j, ∑ y, ∑ k,
      ‖lower (freeMode I r (packet (f j) (y+z))) (T y k (record I r ψ))‖^2)
      ≤ b * (a*N) := by
  refine (sum_le_sum fun j _ => shifted hr ht hb (f j) z ψ).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hb'
  simpa only [Spectral.occ,mode_mass hv] using
    sum_mass_le ψ f (S:=univ) (fun _ _ h => (h (mem_univ _)).elim) hf

theorem position_one (hr : 1 < r) {U : Test I L} (hu : ∀ y, idle r (U y))
    (hb : ∀ y w, ‖U y w‖ ≤ b * ‖w‖) (f : Site L → ℝ) (z : Site L)
    (ψ : Wave (Site L)) :
    (∑ y, ‖lower (freeMode I r (packet f (y+z))) (U y (record I r ψ))‖^2)
      ≤ b^2 * Spectral.mass ψ f := by
  simpa only [Fintype.sum_unique] using
    shifted (T:=fun y (_:Unit) => U y) hr (fun y _ => hu y) (b:=b^2)
      (fun y w => by
        rw [Fintype.sum_unique,← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb y w) 2) f z ψ

end Mirror
end Moat
