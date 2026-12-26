module

public import Moat.BeaconGive

/-! # Loss of the reference signal under a small additional test
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Beacon
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ascent Moat.Pane
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Cloud Moat.Axial Moat.Receiver Moat.Mirror
variable {x z H δ w m β u c b : ℝ} {N : ℕ} {ψ : Wave (Site L)} {Z : Finset (Site L)}
    {Q : Bool → J → Site L → ℝ} {e : Bool → Site L → ℝ}
    {θ : ℝ} {I : Type} [Fintype I] [Nonempty I] {i₀ i₁ i₂ i₃ : I}
open Moat.Dual Moat.LocalTest
variable {y : Site L} {o : Bool} {K : Type} [Fintype K]
    {V : Site L → Bool × K → Op I (Site L)} {P : Bool → K → Site L → ℝ}
    {E : Type} [Fintype E] {F : Bool × K → Site L → ℝ}
    {g : Site L → ℝ} {a s : ℝ}
variable {T U : Bool → Mirror.Test I L} {f σ h : Site L → ℝ}
    {Y W : Finset (Site L)} {S : Bool → Site L → ℝ} {ε : ℝ}
omit [Nonempty I] in
theorem read_add (d : ℝ) (T U : Bool → Mirror.Test I L) (f g : Site L → ℝ)
    (ψ : Wave (Site L)) :
    readout d (T+U) f g ψ = readout d T f g ψ + readout d U f g ψ := by
  simp only [readout,Record.P,bill,Pi.add_apply,Sill.atom_add,mul_add,sum_add_distrib]

theorem read_le (hd : 1 < d) (ha : 0 < a) (hm : 0 ≤ m)
    (hi : ∀ o y, idle d (T o y)) (hb : ∀ o y v, ‖T o y v‖ ≤ a*‖v‖)
    (hu : ‖ψ‖ = 1) (hf : Spectral.mass ψ f ≤ 2*m)
    (hg : Spectral.mass ψ g ≤ 2*m) (hw : area g ≤ m) :
    |readout d T f g ψ| ≤ 6*a*m := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  have he : √(Spectral.mass ψ f * (2*area g + Spectral.mass ψ g)) ≤ 3*m := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have h₀ := area_nonneg g
    have h₁ := Spectral.mass_nonneg ψ g
    exact (mul_le_mul hf (add_le_add (mul_le_mul_of_nonneg_left hw (by norm_num)) hg)
      (by positivity) (by positivity)).trans (by nlinarith [sq_nonneg m])
  have ht (o : Bool) : |Record.P ψ (tag d (T o)) f g| ≤ a*(3*m) := by
    rw [Screen.P_divided ha,abs_mul,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left ((Record.P_bound hu
      ((Mirror.limited hd (hi o) (hb o)).solo ha) f g).trans he) ha.le
  refine (sum_le_sum (fun o _ => ht o)).trans_eq ?_
  rw [Fintype.sum_bool]
  ring

end Beacon
end Moat
