module

public import Moat.LagoonValue

/-! # Transport of trimer synthesis errors through the two contracted legs
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Lagoon
open Moat.Chords Moat.Axial Moat.Mirror Moat.Flux
variable {L : ℕ} [NeZero L] {I J H E : Type} [Fintype I] [Fintype J] [Fintype H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {k v P ζ : Site L} {r d a A B C δ : ℝ} {Z : Finset (Site L)}
    {W : Site L → J × H → ℝ} {Q : J → H → Site L → ℝ}
    {M : Site L → Site L → Bool × Label L → ℝ}
    {V : Site L → Bool × Label L → Op I (Site L)} {ψ : Wave (Site L)}
local notation "𝑿" => Wave (Space I (Site L))
variable {Y : Bool → Site L → Wave (Space I (Site L))} {z : Bool → Site L → ℝ}
local notation "𝑽" => volume L
variable {R : Site L → (Bool × Label L) × H → ℝ} {F : Bool × Label L → H → Site L → ℝ}
local notation "𝑴" => Flux.collapse R F

def bill (d a : ℝ) (M : Site L → Site L → Bool × Label L → ℝ)
    (V : Site L → Bool × Label L → Op I (Site L)) (ψ : Wave (Site L))
    (z : Bool → Site L → ℝ) (Y : Bool → Site L → 𝑿) (v : Site L) :=
  ∑ ζ, ‖observe d a M V ψ ζ v - combine (fun o => z o v) Y ζ‖^2

theorem bound (hR : ∀ P, ∑ i, R P i^2 ≤ A)
    (hF : ∀ j, ∑ i, F j i v^2 ≤ B)
    (h : ∀ ζ o, fourier (Y o) ζ ≠ 0 → |2*value 𝑴 Z ζ v o-z o v| ≤ δ)
    (d a : ℝ) (V : Site L → Bool × Label L → Op I (Site L)) (ψ : Wave (Site L)) :
    bill d a 𝑴 V ψ z Y v ≤
    8*(A*B)*(∑ o, Maple.residual Z (Onyx.line d a V ψ o) (Y o))+
      4*δ^2*(∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2) := by
  have hb := (sum_nonneg fun i _ => sq_nonneg _).trans (hF (true,(0,0)))
  rw [bill,←excess_sum,sum_comm (f:=fun o ζ => ‖fourier (Y o) ζ‖^2),mul_sum,mul_sum,
    ←sum_add_distrib]
  exact sum_le_sum fun ζ _ => Lagoon.single ((contract R F (ζ-v) v hF).trans
    (mul_le_mul_of_nonneg_right (hR _) hb)) (h ζ) d a V ψ

theorem replacement (hR : ∀ P, ∑ i, R P i^2 ≤ A)
    (hF : ∀ j, ∑ i, F j i v^2 ≤ B)
    (h : ∀ ζ o, fourier (Y o) ζ ≠ 0 → |2*value 𝑴 Z ζ v o-z o v| ≤ δ)
    (ha : (∑ o, Maple.residual Z (Onyx.line d a V ψ o) (Y o)) ≤ C)
    (hm : (∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2) ≤ r) :
    bill d a 𝑴 V ψ z Y v ≤ 8*(A*B)*C+4*δ^2*r := by
  have hb := (sum_nonneg fun i _ => sq_nonneg _).trans (hF (true,(0,0)))
  have hx := (sum_nonneg fun i _ => sq_nonneg _).trans (hR 0)
  exact (bound hR hF h d a V ψ).trans (add_le_add
    (mul_le_mul_of_nonneg_left ha (by positivity))
    (mul_le_mul_of_nonneg_left hm (by positivity)))

end Lagoon
end Moat
