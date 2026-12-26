module

public import Moat.OatRows

/-! # Column contraction after arbitrary linear recombination of the narrow cells
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Lotus
open Moat.Spectral Moat.Chords Moat.Shear Moat.Pane
variable {L : ℕ} [NeZero L] {k u v z m j P K l : Site L}
    {X I M J E : Type} [Fintype X] [Fintype I] [Fintype M] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r a d w t b C H δ θ τ σ R : ℝ} {o : Bool} {Z W : Finset (Site L)}
    {μ : Site L → ℝ} {F : Site L → Site L → Site L → ℝ}
    {A : J → Site L → ℝ} {η : Site L → M → E}
    {Y : Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
local notation "𝑿" => Wave X
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

open Moat.Mimosa Moat.Guard Moat.LocalTest Moat.Dual Moat.Sedge

def mix (f : M → ℂ) (η : 𝑲 → M → E) (x : 𝑲) :=
  ∑ m, f m • η x m

def mixCol (f : M → ℂ) (Q : 𝑲 → M × J → E) (x : 𝑲) (j : J) :=
  ∑ m, f m • Q x (m,j)

theorem shield (G : I → X → ℂ) (P : Bool × J → X → ℂ)
    (ha : 0 < a) (o : Bool) (f : M → ℂ) (v : M → 𝑿) :
    ∑ j, ‖∑ m, f m • Aspen.shield G (arm P ha (o,j) (v m))‖^2 ≤
      ‖∑ m, f m • v m‖^2 := by
  refine le_trans ?_ (branch_le P ha o (∑ m, f m • v m))
  refine sum_le_sum fun j _ => ?_
  have hh := (Myrtle.contract G (resolve G one_pos
    (arm P ha (o,j) (∑ m, f m • v m)))).trans (Myrtle.contract _ _)
  simpa only [Aspen.shield,map_sum,map_smul] using hh

theorem column (P : 𝑲 → Bool × J → X → ℂ) (ha : 0 < a) (o : Bool)
    (d t : ℝ) (H : 𝑲 → X → ℂ) (η : 𝑲 → M → 𝑿) (f : M → ℂ) :
    Skein.raw (mixCol f (Aspen.protect d t H (stack P ha o η))) ≤
      ∑ x, ‖mix f η x‖^2 :=
  sum_le_sum fun x _ => shield _ (P x) ha o f (η x)

theorem mixed (f : M → ℂ) (η : 𝑲 → M → E) (K : 𝑲) :
    fourier (mix f η) K = ∑ m, f m • fourier (fun x => η x m) K := by
  simp only [fourier,mix,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun x _ => smul_comm _ _ _

end Lotus
end Moat
