module

public import Moat.AvensCommute
public import Moat.HollyRestore

/-! # Compress a cell by the broad pair frame at its center
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Avens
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


def form (W Z : Finset 𝑲) (U : 𝑲 → 𝑱 → E) (x m : 𝑲) :=
  ∑ j, (Axial.pair Z j m:ℂ) • cell W U x m j

omit [Fintype X] in
theorem compress (hz : Frame r Z) (W : Finset 𝑲) (U : 𝑲 → 𝑱 → 𝑿)
    (T : Module.End ℂ 𝑿) (x : 𝑲) :
    ∑ m, ‖T (form W Z U x m)‖^2 ≤ ∑ m, ∑ j, ‖T (cell W U x m j)‖^2 := by
  refine sum_le_sum fun m _ => ?_
  simp only [form,map_sum,map_smul]
  refine (Lagoon.dual _ _).trans ?_
  rw [double_sum hz,one_mul]

theorem formed (hz : Frame r Z) (W : Finset 𝑲) (U : 𝑲 → 𝑱 → E)
    (x : 𝑲) :
    ∑ m, ‖form W Z U x m‖^2 ≤ ∑ y, 𝒲 W x y * ∑ j, ‖U y j‖^2 := by
  rw [←cells]
  refine sum_le_sum fun m _ => ?_
  refine (Lagoon.dual _ _).trans ?_
  rw [double_sum hz,one_mul]

theorem frequency (W Z : Finset 𝑲) (U : 𝑲 → 𝑱 → E) (m k : 𝑲) :
    fourier (fun x => form W Z U x m) k =
      (entry W m k:ℂ) • ∑ j, (Axial.pair Z j m:ℂ) • fourier (fun y => U y j) k := by
  have he : fourier (fun x => form W Z U x m) k =
      ∑ j, (Axial.pair Z j m:ℂ) • fourier (fun x => cell W U x m j) k := by
    simp only [form,fourier,smul_sum,smul_comm (conj _)]
    exact sum_comm
  rw [he,smul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [cell,hat_smooth]
  exact smul_comm ..

end Avens
end Moat
