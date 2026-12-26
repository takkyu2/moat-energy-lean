module

public import Moat.WrenCore

/-! # Projection of the extension error onto one angular channel
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Wren
open Moat.Chords Moat.Shear Moat.Spectral Moat.EdgeMask Moat.Axial Moat.Aperture
open Moat.Receiver Moat.Flux Moat.Lagoon
variable {L n : ℕ} [NeZero L] {H : Type} [Fintype H]
    {k v P ζ : Site L} {o : Bool}
    {r d a A B C δ θ α ε t w s p u b R : ℝ} {Z Y W X : Finset (Site L)}
    {f g m μ : Site L → ℝ} {U : Bool → Site L → ℝ}
    {F : Bool → Label L → Site L → ℝ} {G Q : Bool → H → Site L → ℝ}
local notation "𝒴" => disk L p
local notation "𝒲" => disk L (p+16*s)
local notation "𝚫" => (2*(n:ℝ)*u)

variable {D : ℝ} {T T' : Site L → (Bool × Label L) × H → ℝ}
    {Q' : Bool × Label L → H → Site L → ℝ}

theorem slice (hw : Pane.Frame r W) (M N : Site L → Site L → Bool × Label L → ℝ)
    (ζ v : Site L) (o : Bool) :
    (Lagoon.value M W ζ v o-Lagoon.value N W ζ v o)^2 ≤
      ∑ j, (M (ζ-v) v j-N (ζ-v) v j)^2 := by
  rw [Lagoon.value,Lagoon.value,←sum_sub_distrib]
  simp_rw [←sub_mul]
  refine (sum_mul_sq_le_sq_mul_sq ..).trans ?_
  rw [double_sum hw, mul_one,Fintype.sum_prod_type (α₁:=Bool)]
  exact single_le_sum (f:=fun b => ∑ i, (M (ζ-v) v (b,i)-N (ζ-v) v (b,i))^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ o)

theorem change (hw : Pane.Frame r W) (hc : 0 ≤ C)
    (ht : ∑ i, (T (ζ-v) i-T' (ζ-v) i)^2 ≤ D)
    (hq : ∀ i, ∑ j, Q' i j v^2 ≤ C) (o : Bool) :
    (Lagoon.value (collapse T Q') W ζ v o-Lagoon.value (collapse T' Q') W ζ v o)^2 ≤ D*C := by
  refine (slice hw _ _ ζ v o).trans ?_
  have he := Lagoon.contract (fun P i => T P i-T' P i) Q' (ζ-v) v hq
  simp only [collapse,sub_mul,sum_sub_distrib] at he
  exact he.trans (mul_le_mul_of_nonneg_right ht hc)

end Wren
end Moat
