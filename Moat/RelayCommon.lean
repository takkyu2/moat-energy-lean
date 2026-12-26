module

public import Moat.RelayList
public import Moat.RelayFuel

/-! # A common dominating list for the low normal terms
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


def normalPart (r : ℝ) (B : K → J → Site L → ℝ)
    (V : Site L → K → Op I (Site L)) (ψ : Wave (Site L)) :=
  ∑ y, ∑ k, ∑ j, ‖V y k (record I r (lower (packet (B k j) y) ψ))‖^2

def common (B : K → J → Site L → ℝ) (Q : H → Site L → ℝ) :=
  ∀ k, ∃ e : J ↪ H, B k = Q ∘ e

omit [NeZero L] [Fintype K] in
theorem common.bound (h : common B Q) (k : K) (g : (Site L → ℝ) → ℝ)
    (hg : ∀ f, 0 ≤ g f) : ∑ j, g (B k j) ≤ ∑ i, g (Q i) := by
  obtain ⟨e,he⟩ := h k
  have ht := sum_le_sum_of_subset_of_nonneg (f:=fun i => g (Q i))
    (subset_univ (univ.image e)) (fun i _ _ => hg _)
  rw [sum_image e.injective.injOn] at ht
  rw [he]
  exact ht

theorem normal_common (hr : 1 < r) (h : common B Q)
    (hv : ∀ y v, ∑ k, ‖V y k v‖^2 ≤ M*‖v‖^2)
    (ψ : Wave (Site L)) :
    normalPart r B V ψ ≤ M * ∑ i, Spectral.mass ψ (Q i) := by
  simp_rw [←packet_mass]
  rw [sum_comm (f:=fun i y => ‖lower (packet (Q i) y) ψ‖^2),mul_sum]
  refine sum_le_sum fun y _ => ?_
  refine (sum_le_sum (s:=univ) fun k _ => h.bound k
    (fun f => ‖V y k (record I r (lower (packet f y) ψ))‖^2)
    (fun _ => sq_nonneg _)).trans ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun i _ => by
    simpa only [preserve I hr] using hv y (record I r (lower (packet (Q i) y) ψ))

theorem measured {N : ℕ} {u : Repulsion} (hr : 1 < r) (h : common B Q)
    (hv : ∀ y v, ∑ k, ‖V y k v‖^2 ≤ M*‖v‖^2) (hm : 0 ≤ M)
    (hq : ∀ q, ∑ i, Q i q ^ 2 ≤ a) (hψ : State u N ψ) :
    normalPart r B V ψ ≤ M * (a*N) := by
  refine (normal_common hr h hv ψ).trans (mul_le_mul_of_nonneg_left ?_ hm)
  simpa only [Spectral.occ,mode_mass hψ] using
    sum_mass_le ψ Q (S:=univ) (fun _ _ he => (he (mem_univ _)).elim) hq

end Relay
end Moat
