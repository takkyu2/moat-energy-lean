module

public import Moat.Relay
public import Moat.OrbitHigh
public import Moat.ScreenTotal

/-! # Annihilators above the cutoff survive compression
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


def axis (I : Type) [Fintype I] (r : ℝ) (q : Site L) :=
  physical I r (fun x => conj (plane q x))

def restricted (δ r : ℝ) (A : Op I (Site L)) :=
  ∀ q, δ ≤ height q → quiet (axis I r q) A

def reduce (r : ℝ) (T : Site L → J → Op I (Site L)) (y : Site L) (j : J) :=
  project I r ∘ₗ T y j

omit [Fintype J] in
theorem high (hr : 1 < r) (ht : ∀ y j, restricted δ r (T y j)) :
    Orbit.High δ r (reduce r T) := by
  intro y i q hq v
  simp only [reduce,project,LinearMap.comp_apply,Orbit.incoming I hr]
  change record I r (lower (fun x => conj (plane q x)) _) = _
  rw [remove,←axis,ht y i q hq _,axis,embed I hr]
  rfl

theorem packet_zero (hr : 1 < r) (i : I) (f : Site L → ℝ) (y q : Site L) (hf : f q = 0) :
    overlap (axis I r q) (privateMode r i (Spectral.packet f y)) = 0 := by
  rw [axis,separate hr,overlap]
  simp only [←map_mul,←map_sum,mul_comm (plane _ _),Screen.packet_plane,hf,
    Complex.ofReal_zero,zero_mul,map_zero]

omit [Fintype J] in
theorem reduce_same (hr : 1 < r) (T : Site L → J → Op I (Site L))
    (y : Site L) (j : J) (v : Wave (Space I (Site L))) (w : Wave (Site L)) :
    ⟪reduce r T y j v,record I r w⟫_ℂ = ⟪T y j v,record I r w⟫_ℂ :=
  orthogonal hr (T y j v) w

theorem bound (hr : 1 < r) (ht : ∀ y v, ∑ j, ‖T y j v‖^2 ≤ M*‖v‖^2)
    (y : Site L) (v : Wave (Space I (Site L))) :
    ∑ j, ‖reduce r T y j v‖^2 ≤ M*‖v‖^2 :=
  (sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (decrease hr (T y j v)) 2).trans (ht y v)

end Relay
end Moat
