module

public import Moat.MimosaResult
public import Moat.MapleBridge

/-! # Column contractions and the spatially localized frame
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


def cell (Z : Finset 𝑲) (A : 𝑲 → J → E) (x m : 𝑲) (j : J) :=
  Sieve.smooth (entry Z m) (fun y => A y j) x

theorem cells (Z : Finset 𝑲) (A : 𝑲 → J → E) (x : 𝑲) :
    (∑ m, ∑ j, ‖cell Z A x m j‖^2) = ∑ y, 𝒲 Z x y*(∑ j, ‖A y j‖^2) := by
  rw [sum_comm]
  simp only [cell,Sieve.smooth,localized,mul_sum]
  exact sum_comm

theorem cell_bound (hz : Frame r Z) (A : 𝑲 → J → E)
    (h : ∀ y, ∑ j, ‖A y j‖^2 ≤ b) (x : 𝑲) :
    (∑ m, ∑ j, ‖cell Z A x m j‖^2) ≤ b := by
  rw [cells]
  refine le_trans (sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (h y) ((Axial.kernel hz).pos x y)) ?_
  rw [←sum_mul,Axial.row hz,one_mul]

def read (Q : 𝑲 → Bool × J → X → ℂ) (ha : 0 < a) (o : Bool)
    (v : 𝑲 → 𝑿) (x : 𝑲) (j : J) :=
  arm (Q x) ha (o,j) (v x)

theorem vector (hz : Frame r Z) (Q : 𝑲 → Bool × J → X → ℂ) (ha : 0 < a)
    (o : Bool) (v : 𝑲 → 𝑿) (hv : ∀ y, ‖v y‖^2 ≤ b) (x : 𝑲) :
    ∑ m, ∑ j, ‖cell Z (read Q ha o v) x m j‖^2 ≤ b :=
  cell_bound hz _ (fun y => (branch_le (Q y) ha o _).trans (hv y)) x

omit [Fintype X] in
theorem localize (Z : Finset 𝑲) (A : 𝑲 → J → 𝑿) (T : Module.End ℂ 𝑿) (x : 𝑲) :
    (∑ m, ∑ j, ‖T (cell Z A x m j)‖^2) =
      ∑ y, 𝒲 Z x y*(∑ j, ‖T (A y j)‖^2) := by
  rw [←cells]
  simp only [cell,Sieve.smooth,map_smul,map_sum]

end Avens
end Moat
