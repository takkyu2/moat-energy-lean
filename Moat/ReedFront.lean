module

public import Moat.ReedSpin

/-! # Rotating the fine aperture and the whole localized pair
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
omit [NeZero L] in
theorem turn_pieces {r : ℝ} {x : Site L} (hx : x ∈ pieces L r) : turn L x ∈ pieces L r := by
  have h (z : Site L) (hz : z ∈ Cloud.part L r) : turn L z ∈ Cloud.part L r :=
    mem_product.mpr (mem_product.mp hz).symm
  rcases mem_union.mp hx with ht|ht
  · exact mem_union_left _ (h _ ht)
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  exact mem_union_right _ (mem_image.mpr ⟨turn L z,h z hz,rfl⟩)

omit [NeZero L] in
theorem turn_soft (r : ℝ) (n : ℕ) (x : Site L) :
    soften (pieces L r) (Cloud.base (pieces L r)) n (turn L x) =
      soften (pieces L r) (Cloud.base (pieces L r)) n x := by
  induction n generalizing x with
  | zero =>
    have h : turn L x ∈ pieces L r ↔ x ∈ pieces L r :=
      ⟨fun hx => turn_pieces hx,turn_pieces⟩
    simp only [soften,Cloud.base,h]
  | succ n ih =>
    simp only [soften,Cloud.avg]
    congr 1
    symm
    exact sum_bij' (fun z _ => turn L z) (fun z _ => turn L z)
      (fun _ h => turn_pieces h) (fun _ h => turn_pieces h)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun z _ => (ih (x-z)).symm)

omit [NeZero L] in
theorem turn_front (r : ℝ) (m : Site L → ℝ) (i : Site L) :
    Screen.front (pieces L r) m (turn L i) ∘ turn L =
      Screen.front (pieces L r) (m ∘ turn L) i := by
  funext k
  rw [Function.comp_apply,Screen.front,Screen.front,
    show turn L k - turn L i = turn L (k-i) from rfl,turn_soft]
  rfl

theorem turn_line (M : Family L Unit (Site L)) (ψ : Wave (Site L)) (r : ℝ)
    (f g : Site L → ℝ) :
    Localized.line (swing (turn L) M) (rotated ψ) f (Screen.front (pieces L r) g) =
      Localized.line M ψ (f ∘ turn L) (Screen.front (pieces L r) (g ∘ turn L)) := by
  symm
  unfold Localized.line
  refine Fintype.sum_equiv (turn L) _ _ fun k => ?_
  have hh := turn_P ψ (fun x => M x () k) f (Screen.front (pieces L r) g (turn L k))
  rw [turn_front] at hh
  exact hh.symm

theorem turn_cut (f : Site L → ℝ) (t : ℝ) :
    cut (shell L t) f ∘ turn L = cut (shell L t) (f ∘ turn L) := by
  funext k
  simp only [Function.comp_apply,cut,mem_shell,turn_g]

theorem turn_cap (d t : ℝ) :
    (innerCut L d t) ∘ turn L = Axial.cap d t true :=
  turn_cut _ _

end Reed
end Moat
