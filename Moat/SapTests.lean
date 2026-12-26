module

public import Moat.BowerBand
public import Moat.ConduitMatch

/-! # Transport of the extra private witness through a flat filter
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Sap
open Moat.Chords Moat.Spectral Moat.Axial Moat.Mirror Moat.Receiver Moat.Pane
open Moat.Escort Moat.Conduit
variable {L : ℕ} [NeZero L] {I J K : Type} [Fintype I] [Nonempty I] [Fintype J] [Fintype K]
    {r a b D α β d s v w : ℝ} {ψ : Wave (Site L)} {k q : Site L} {o : Bool}
    {i j l i₀ i₁ : I} {Z W : Finset (Site L)}
    {P : Bool × K → Site L → ℝ} {F : Bool → K → Site L → ℝ}
    {V V' : Site L → Bool × K → Op I (Site L)}
    {σ χ f g m : Site L → ℝ} {U : J → Site L → ℝ}

def full (r : ℝ) (i₀ i₁ : I) (P : Bool × K → Site L → ℝ) (F : Bool → K → Site L → ℝ)
    (V : Site L → Bool × K → Op I (Site L)) :=
  Sill.give r i₀ (groups P) V + Sill.give r i₁ F V

def rest (r : ℝ) (i₀ i₁ : I) (P : Bool × K → Site L → ℝ) (F : Bool → K → Site L → ℝ)
    (χ : Site L → ℝ) (V V' : Site L → Bool × K → Op I (Site L)) :=
  Sill.give r i₁ F V + smear χ (full r i₀ i₁ P F V')

def total (r : ℝ) (i₀ i₁ : I) (P : Bool × K → Site L → ℝ) (F : Bool → K → Site L → ℝ)
    (χ : Site L → ℝ) (V V' : Site L → Bool × K → Op I (Site L)) :=
  Sill.give r i₀ (groups P) V + rest r i₀ i₁ P F χ V V'

omit [Nonempty I] in
theorem transport (h₀ : Clear i₀ i j l) (h₁ : Clear i₁ i j l)
    (r β b : ℝ) (W : Finset (Site L)) (f g : Site L → ℝ)
    (U : J → Site L → ℝ) (ha : 0 < a) (c : I) (m : Site L → ℝ)
    (P : Bool × K → Site L → ℝ) (F : Bool → K → Site L → ℝ)
    (V : Site L → Bool × K → Op I (Site L)) :
    let A := send r β b i j l W f g U ha c m
    full r i₀ i₁ P F (carry A V) = applyTo A (full r i₀ i₁ P F V) := by
  intro A
  unfold full
  rw [show Sill.give r i₀ (groups P) (carry A V) = _ from
    h₀.give r β b W f g U ha c m (groups P) V,
    show Sill.give r i₁ F (carry A V) = _ from h₁.give r β b W f g U ha c m F V]
  funext o y
  apply LinearMap.ext
  intro x
  simp only [A,applyTo,Pi.add_apply,LinearMap.comp_apply,LinearMap.add_apply,map_add]

theorem raw (h₀ : Clear i₀ i j l) (h₁ : Clear i₁ i j l)
    (hw : ∀ k, σ k ≠ 0 → χ k = 1)
    (r β b : ℝ) (W : Finset (Site L)) (f g : Site L → ℝ)
    (U : J → Site L → ℝ) (ha : 0 < a)
    (P : Bool × K → Site L → ℝ) (F : Bool → K → Site L → ℝ)
    (V : Site L → Bool × K → Op I (Site L)) (m : Site L → ℝ) (ψ : Wave (Site L)) :
    let A₁ := send r β b i j l W f g U ha i f
    let A₂ := send r β b i j l W f g U ha j g
    Sill.target σ r m (total r i₀ i₁ P F χ (carry A₁ V) (carry A₂ V)) ψ =
      Sill.target σ r m (Thicket.applied r β b i j l W f g U ha (full r i₀ i₁ P F V)) ψ := by
  intro A₁ A₂
  have hx : Thicket.applied r β b i j l W f g U ha (full r i₀ i₁ P F V) =
      full r i₀ i₁ P F (carry A₁ V)+full r i₀ i₁ P F (carry A₂ V) := by
    dsimp only [A₁,A₂]
    rw [transport h₀ h₁,transport h₀ h₁]
    funext o y
    apply LinearMap.ext
    intro v
    simp only [Thicket.applied,applyTo,Pi.add_apply,LinearMap.comp_apply,LinearMap.add_apply]
  rw [hx,total,rest,←add_assoc]
  refine (Conduit.two_equal (σ:=σ) ?_ m m m (fun _ => m)).1
  intro o k q hk
  simp only [Conduit.smear,Pi.add_apply,Sill.atom_add,Sieve.filter_tag,Sieve.atom,hw _ hk,one_mul,full]

end Sap
end Moat
