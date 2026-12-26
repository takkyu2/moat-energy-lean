module

public import Moat.BowerMove

/-! # The exchanged trial with its private test kept explicit
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Bower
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
variable {X : Finset (Site L)}
open Moat.Tray

open Moat.Reed

theorem moved (hd : 1 < d) (hc : 0 < c) (ha : 0 < a) (β b : ℝ) (i j l : I)
    (W₀ : Finset (Site L)) (f g m p₀ : Site L → ℝ)
    (U : J → Site L → ℝ) (X : Finset (Site L)) (n : ℕ) (Z Y W : Finset (Site L))
    (ψ : Wave (Site L)) (T : Mirror.Test I L) :
    let H := Escort.send d β b i j l W₀ f g U ha i f
    let H' := Escort.send d β b i j l W₀ f g U ha j g
    P ψ (Sieve.mask (Vane.window X n Z Y W) (tag d (fun y => (H y+H' y) ∘ₗ T y))) m p₀ =
      c * Localized.line (family d l c (Bower.back X n Z Y W p₀)
        (arm d β b i j l W₀ f g U ha T)) ψ (f+g) (Screen.front Z m) := by
  intro H H'
  have hh : (fun y => (H y+H' y) ∘ₗ T y) = put d i f (arm d β b i j l W₀ f g U ha T) +
      put d j g (arm d β b i j l W₀ f g U ha T) := by
    funext y
    apply LinearMap.ext
    intro v
    simp only [H,H',Escort.send,put,Reed.arm,LinearMap.comp_apply,
      LinearMap.add_apply,Pi.add_apply]
  rw [hh]
  exact Bower.into hd hc i j l ψ _ X n Z Y W f g m p₀

end Bower
end Moat
