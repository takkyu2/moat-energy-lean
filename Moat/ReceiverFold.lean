module

public import Moat.ReceiverSeed
public import Moat.BeltUniform

/-! # Grouping the axis with the first index of the guarded test
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Receiver
open Moat.Dual Moat.LocalTest Moat.Guard Moat.Mirror
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {X I K H : Type} [Fintype X] [Fintype I] [Fintype K] [Fintype H]
    {a b c d t r s : ℝ}
open Moat.Chords Moat.Spectral
variable [Nonempty I] {δ D : ℝ} {i j : I} {k y : Site L}
    {f : Site L → ℝ} {p : K → Site L → ℝ} {q : J → Site L → ℝ}
    {B : K → H → Site L → ℝ} {Q : J → Site L → ℝ}
variable {E : Type} [Fintype E]
    {e : E → Site L → ℝ} {o : I} {U : Mirror.Test I L}
variable {l : I} {x z : ℝ}
open Moat.Ascent
variable {A C Y P R α η β γ ε ρ : ℝ}
    {u : Bool → K → Site L → ℝ} {w : Bool → H → Site L → ℝ}
    {W : Site L → Bool × K × H → ℝ}
    {T : Site L → (Bool × K) × H → Op I (Site L)}
    {F : Bool → H → Site L → ℝ} {V : Site L → Bool × K → Op I (Site L)}

def byAxis (K : Type) (F : Bool → H → Site L → ℝ) (k : Bool × K) := F k.1

def bothAxes (F : Bool → H → Site L → ℝ) (k : Bool × H) := F k.1 k.2

omit [Fintype H] [NeZero L] in
theorem by_common (K : Type) (F : Bool → H → Site L → ℝ) :
    Relay.common (byAxis K F) (bothAxes F) := by
  intro k
  exact ⟨⟨fun h => (k.1,h),fun _ _ he => congrArg Prod.snd he⟩,rfl⟩

omit [NeZero L] in
theorem both_sum (hf : ∀ o v, ∑ h, (F o h v)^2 ≤ C) (v : Site L) :
    ∑ j, (bothAxes F j v)^2 ≤ 2*C := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,two_mul]
  exact add_le_add (hf _ _) (hf _ _)

def fold (W : Site L → Bool × K × H → ℝ) (v : Site L) (k : (Bool × K) × H) :=
  W v (k.1.1,k.1.2,k.2)

def flat (T : Site L → (Bool × K) × H → Op I (Site L))
    (v : Site L) (k : Bool × K × H) := T v ((k.1,k.2.1),k.2.2)

omit [NeZero L] [Nonempty I] [Fintype I] in
theorem flat_sum (T : Site L → (Bool × K) × H → Op I (Site L))
    (y : Site L) (v : Wave (Space I (Site L))) :
    ∑ k, ‖flat T y k v‖^2 = ∑ k, ‖T y k v‖^2 := by
  simp only [flat,Fintype.sum_prod_type]

omit [Nonempty I] in
theorem fold_test (r : ℝ) (T : Site L → (Bool × K) × H → Op I (Site L))
    (W : Site L → Bool × K × H → ℝ) (Z : Finset (Site L))
    (m : Site L → Site L → ℝ) (ψ : Wave (Site L)) :
    Orbit.test r (Trio.smooth Z W) (flat T) m ψ =
      Orbit.test r (Trio.smooth Z (fold W)) T m ψ := by
  simp only [Orbit.test,Orbit.line,Fintype.sum_prod_type,flat,Trio.smooth,
    Lens.blur,Trio.row,fold]

omit [NeZero L] in
theorem fold_located (hw : Shear.Located α η δ A W) : Shear.Located α η δ A (fold W) := by
  intro k hk
  have hn : W k ≠ 0 := by
    intro he
    exact hk (funext fun _ => congrFun he _)
  obtain ⟨o,u,w,he,hq⟩ := hw k hn
  refine ⟨o,u,w,he,?_⟩
  simpa only [fold,Fintype.sum_prod_type] using hq

end Receiver
end Moat
