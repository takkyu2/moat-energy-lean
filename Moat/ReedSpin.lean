module

public import Moat.ReedTurn

/-! # Isometric exchange for marked families and pair functionals
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Reed
open Moat.Chords Moat.Shear
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Aperture Moat.Cloud Moat.Across Moat.Spectral Moat.Pane
variable {Z Y W : Finset (Site L)} {s ε b a τ β h m w u : ℝ}
    {f g p₀ χ : Site L → ℝ} {N n : ℕ} {ψ : Wave (Site L)}
    {I : Type} [Fintype I] [Nonempty I] {i j l : I}
    {U : J → Site L → ℝ}
open Moat.Mirror Moat.Dual Moat.Record Moat.Receiver Moat.Localized
variable {T : Mirror.Test I L} {T₀ : Bool → Mirror.Test I L}
    {Q : Site L → Site L → ℝ} {y : Site L} {c : ℝ}
open Moat.Side
variable {M : Family L Unit J} {R : Tag L}
def spinTag (R : Tag L) : Tag L :=
  fun x => rot L ∘ₗ R (turn L x) ∘ₗ rot L

def swing (e : J ≃ J) (M : Family L Unit J) : Family L Unit J :=
  fun x i j => spinTag (fun y => M y i (e j)) x

theorem clean (hc : Screen.Clean R) : Screen.Clean (spinTag R) := by
  intro x z φ
  have h : Screen.spare z ∘ spin L = Screen.spare (z ∘ turn L) := rfl
  simp only [spinTag,LinearMap.comp_apply,rot,bring,h]
  rw [hc,bring,show Screen.spare (z ∘ turn L) ∘ spin L = Screen.spare z from rfl]

theorem swing_free (e : J ≃ J) (hm : Free M) : Free (swing e M) := by
  constructor
  · intro x φ
    have h := hm.1 (turn L x) (rot L φ)
    simp only [swing,spinTag,LinearMap.comp_apply,rot,embed_norm,Fintype.sum_unique] at h ⊢
    exact le_trans (le_of_eq (Fintype.sum_equiv e _ _ (fun j => rfl))) h
  intro x i j f φ
  exact clean (R:=fun y => M y i (e j)) (fun y => hm.2 y i (e j)) x f φ

theorem turn_leg (ψ : Wave (Site L)) (x k q : Site L) :
    Spectral.leg (rotated ψ) (turn L x) (turn L k) (turn L q) =
      rotated (Spectral.leg ψ x k q) := by
  rw [Spectral.leg,turn_plane,turn_plane,turn_mode,turn_mode,Spectral.leg]
  rw [rotated,rotated,map_smul]

theorem turn_atom (ψ : Wave (Site L)) (R : Tag L) (k q : Site L) :
    Spectral.atom (rotated ψ) (spinTag R) (turn L k) (turn L q) =
      Spectral.atom ψ R k q := by
  unfold Spectral.atom
  symm
  refine Fintype.sum_equiv (turn L) _ _ fun x => ?_
  rw [turn_leg,dye,dye,spinTag,LinearMap.comp_apply,LinearMap.comp_apply,twice_rot,
    show turn L (turn L x) = x from rfl,rot,embed_inner]

theorem turn_P (ψ : Wave (Site L)) (R : Tag L) (f g : Site L → ℝ) :
    P (rotated ψ) (spinTag R) f g = P ψ R (f ∘ turn L) (g ∘ turn L) := by
  unfold P bill
  symm
  refine Fintype.sum_equiv (turn L) _ _ fun k => ?_
  refine Fintype.sum_equiv (turn L) _ _ fun q => ?_
  rw [turn_atom]
  rfl

end Reed
end Moat
