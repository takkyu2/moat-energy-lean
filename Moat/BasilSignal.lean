module

public import Moat.AvensProjection

/-! # Recover the narrow frame from an approximate position space test
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Basil
open Moat.Chords Moat.Spectral Moat.Pane Moat.Axial Moat.Sieve
variable {L : ℕ} [NeZero L] {x y z k m : Site L} {a b d e r s : ℝ}
    {Z W : Finset (Site L)} {σ : Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "𝑲" => Site L
local notation "𝒲" => Axial.window
set_option maxHeartbeats 900000

open Moat.LocalTest Moat.Mimosa
variable {X J : Type} [Fintype X] [Fintype J]
    {P Q : Site L → Bool × J → X → ℂ} {o : Bool} {ha : 0 < a}
local notation "𝑿" => Wave X
set_option maxHeartbeats 1400000

open Moat.Valve
variable {B C : Bool × J → X → ℂ}
variable {v w : Site L → Wave X}

local notation "𝑱" => Axial.Label L
variable {U : Site L → Axial.Label L → E}


theorem signal (hw : Frame s W) (hz : Frame r Z) (b : ℝ)
    (U V : 𝑲 → 𝑱 → E) (Y : 𝑲 → E) :
    ∑ k, ∑ m, ‖(b:ℂ) • fourier (fun x => Avens.form W Z U x m) k -
        (entry W m k:ℂ) • fourier Y k‖^2 ≤
      4*(∑ x, ∑ j, ‖(b:ℂ) • U x j - V x j‖^2) + 4*Maple.residual Z V Y +
      2*10^12*(s/r)*(∑ k, ‖fourier Y k‖^2) := by
  let T := fun x j => (b:ℂ) • U x j
  have hs := sum_le_sum (s:=univ) fun k _ => Avens.projection hw hz b U k (fourier Y k)
  have ht (j : 𝑱) (k : 𝑲) :
      (b:ℂ) • fourier (fun y => U y j) k = fourier (fun y => T y j) k := by
    simp only [T,fourier,smul_sum,smul_comm (b:ℂ)]
  simp only [ht,sum_add_distrib,←mul_sum] at hs
  have hh : Maple.residual Z T Y ≤ 2*((∑ x, ∑ j, ‖T x j-V x j‖^2) + Maple.residual Z V Y) := by
    rw [Maple.parse,Maple.parse,←sum_add_distrib,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [←sum_add_distrib,mul_sum]
    exact sum_le_sum fun j _ => Maple.split _ _ _
  refine hs.trans (add_le_add ?_ le_rfl)
  change 2*Maple.residual Z T Y ≤ 4*(∑ x, ∑ j, ‖T x j-V x j‖^2) + _
  linarith only [hh]

end Basil
end Moat
