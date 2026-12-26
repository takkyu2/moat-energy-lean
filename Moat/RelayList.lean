module

public import Moat.RelayRestrict

/-! # Two realizations of the low creation paired with the first record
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


def privateList (r : ℝ) (i : I) (B : K → J → Site L → ℝ)
    (V : Site L → K → Op I (Site L)) (y : Site L) (u : K × J) :=
  raise (privateMode r i (packet (B u.1 u.2) y)) ∘ₗ V y u.1

def freeList (r : ℝ) (B : K → J → Site L → ℝ)
    (V : Site L → K → Op I (Site L)) (y : Site L) (u : K × J) :=
  raise (freeMode I r (packet (B u.1 u.2) y)) ∘ₗ V y u.1

omit [Fintype J] [Fintype K] in
theorem replace (hr : 1 < r) (i : I) (B : K → J → Site L → ℝ)
    (V : Site L → K → Op I (Site L)) :
    reduce r (privateList r i B V) = reduce r (freeList r B V) := by
  funext y u
  apply LinearMap.ext
  intro v
  exact redirect hr i _ (V y u.1 v)

omit [Fintype J] [Fintype K] in
theorem allowed (hr : 1 < r) (i : I)
    (hb : ∀ k j q, δ ≤ height q → B k j q = 0)
    (hv : ∀ y k, restricted δ r (V y k)) :
    Orbit.High δ r (reduce r (privateList r i B V)) := by
  apply high hr
  intro y u q hq v
  simp only [privateList,LinearMap.comp_apply,lower_raise,packet_zero hr _ _ _ _ (hb _ _ _ hq),
    zero_smul,add_zero,hv y u.1 q hq v]

omit [Fintype J] [Fintype K] in
theorem free_sq (hr : 1 < r) (hv : ∀ y k, idle r (V y k))
    (B : K → J → Site L → ℝ) (ψ : Wave (Site L))
    (y : Site L) (k : K) (j : J) :
    ‖freeList r B V y (k,j) (record I r ψ)‖^2 =
      ‖V y k (record I r (lower (packet (B k j) y) ψ))‖^2 +
        r*weight (packet (B k j) y)*‖V y k (record I r ψ)‖^2 :=
  generated hr (hv y k) (packet (B k j) y) ψ

end Relay
end Moat
