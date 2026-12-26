module

public import Moat.RelayCommon

/-! # Index-uniform commutator and normal costs for the low creation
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

variable {B : K → J → Site L → ℝ}
    {H : Type} [Fintype H] {Q : H → Site L → ℝ}


theorem price (hr : 1 < r) (hv : ∀ y k, idle r (V y k))
    (ht : ∀ k, ∑ j, area (B k j) ≤ b * volume L)
    (ψ : Wave (Site L)) :
    energy r (freeList r B V) ψ ≤ normalPart r B V ψ + r*b*energy r V ψ := by
  have hv' := volume_pos L
  have hr' := zero_lt_one.trans hr
  simp only [energy,Fintype.sum_prod_type (α₁:=K) (α₂:=J),free_sq hr hv,sum_add_distrib,normalPart]
  refine add_le_add le_rfl ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [←sum_mul,←mul_sum]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hr'.le
  refine (sum_le_sum fun j _ => packet_weight (B k j) y).trans ?_
  rw [←sum_div,div_le_iff₀ hv']
  exact ht k

open Moat.Orbit Moat.Trio

theorem total {N : ℕ} {u : Repulsion} {W : Site L → K × J → ℝ}
    (hr : 1 < r) (i : I) (h : common B Q)
    (hu : ∀ P, pairSum δ P * ∑ j, W P j ^ 2 ≤ D) (hD : 0 ≤ D)
    (hv : ∀ y k, idle r (V y k))
    (ht : ∀ k, ∑ j, area (B k j) ≤ b * volume L)
    (hf : ∀ y v, ∑ k, ‖V y k v‖^2 ≤ M*‖v‖^2) (hm : 0 ≤ M)
    (hq : ∀ q, ∑ i, Q i q ^ 2 ≤ a) (hψ : State u N ψ) :
    fuel δ r W (reduce r (privateList r i B V)) ψ ≤
      D * (M*(a*N) + r*b*energy r V ψ) := by
  rw [replace hr]
  refine (fuel_reduce hr hu hD _ ψ).trans (mul_le_mul_of_nonneg_left ?_ hD)
  exact (price hr hv ht ψ).trans (add_le_add (measured hr h hf hm hq hψ) le_rfl)

end Relay
end Moat
