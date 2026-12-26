module

public import Moat.TwinReady

/-! # Removing the moving convolution inside the low total momentum window
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Twin
open Moat.Chords Moat.Shear Moat.Spectral Moat.Ascent Moat.Pane
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}

open Moat.Escort Moat.Axial Moat.Mirror Moat.Receiver Moat.Cloud Moat.Aperture
variable {x z H δ w m β u c b θ a s τ ε D R β₀ Λ ρ : ℝ}
    {N : ℕ} {ψ : Wave (Site L)} {Z W Y Z₀ : Finset (Site L)}
    {I : Type} [Fintype I] [Nonempty I] {i₀ i₁ i₂ i₃ i j l : I}
    {J₀ : Type} [Fintype J₀] {U : J → Site L → ℝ} {Q₀ : Bool → J₀ → Site L → ℝ}
    {f g : Site L → ℝ}
local notation "𝒵" => pieces L r
local notation "𝑌" => pieces L s
local notation "𝑉" => volume L
local notation "𝒇" => Axial.core (L:=L) θ τ
local notation "𝒈" => outer (L:=L) θ τ t
local notation "𝑭" => clip 𝑌 θ τ
local notation "𝑬" => parts 𝑌 (scarf θ τ u β₀)
local notation "𝑸" => Roving.grid 𝒵 Q₀

omit [Nonempty I] in
theorem raw (hi : Clear i₀ i j l) (hj : Clear i₁ i j l)
    (hw : Admissible (8*r) W) (hz : Frame r 𝒵)
    {σ : Site L → ℝ} (hs : ∀ k, σ k ≠ 0 → gap k 0 ≤ 2*(4*r))
    (d β b : ℝ) (f g : Site L → ℝ) (U : J → Site L → ℝ) (ha : 0 < a)
    (Z : Finset (Site L)) (θ τ u : ℝ)
    (V : Site L → Bool × Label L → Op I (Site L)) (w : Site L → ℝ) (ψ : Wave (Site L)) :
    let A₁ := send d β b i j l W f g U ha i f
    let A₂ := send d β b i j l W f g U ha j g
    let χ := Roving.pad 𝒵 W r
    let T₀ := Beacon.whole d i₀ i₁ Z θ τ u V
    let T := Beacon.mainTest d i₀ Z θ τ (carry A₁ V)
    let S := Conduit.errorTest d i₀ i₁ Z θ τ u χ (carry A₁ V) (carry A₂ V)
    Sill.target σ d w (T+S) ψ = Sill.target σ d w (applyTo (A₁+A₂) T₀) ψ := by
  intro A₁ A₂ χ T₀ T S
  have h₁ : T+S = applyTo A₁ T₀ + Conduit.smear χ (applyTo A₂ T₀) := by
    dsimp only [S,T,A₁,A₂,Conduit.errorTest]
    rw [←add_assoc,←Beacon.whole,Escort.whole hi hj,Escort.whole hi hj]
  have h₂ : applyTo (A₁+A₂) T₀ = applyTo A₁ T₀+applyTo A₂ T₀ := by
    funext o y
    apply LinearMap.ext
    intro v
    simp only [applyTo,Pi.add_apply,LinearMap.comp_apply,LinearMap.add_apply]
  rw [h₁,h₂]
  refine (Conduit.two_equal (σ:=σ) ?_ w w w (fun _ => w)).1
  intro o k q hk
  have he : χ (k+q) = 1 := Roving.plateau hz hw _ (hs _ hk)
  simp only [Conduit.smear,Pi.add_apply,Sill.atom_add,Sieve.filter_tag,Sieve.atom,he,one_mul]

omit [Nonempty I] in
theorem roll (T : Bool → Mirror.Test I L)
    (d β b : ℝ) (i j l : I) (W : Finset (Site L)) (f g : Site L → ℝ)
    (U : J → Site L → ℝ) (ha : 0 < a) :
    let A₁ := send d β b i j l W f g U ha i f
    let A₂ := send d β b i j l W f g U ha j g
    let H := fun y (o : Bool × Unit) => handle d β b i j l W f g U ha y ∘ₗ T o.1 y
    applyTo (A₁+A₂) T =
      Sill.give d i (fun _ (_ : Unit) => f) H + Sill.give d j (fun _ (_ : Unit) => g) H := by
  intro A₁ A₂ H
  funext o y
  apply LinearMap.ext
  intro v
  simp only [A₁,A₂,H,applyTo,send,Sill.give,Fintype.sum_unique,Pi.add_apply,
    LinearMap.comp_apply,LinearMap.add_apply]
  rfl

end Twin
end Moat
