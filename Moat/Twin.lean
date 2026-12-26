module

public import Moat.EscortExtra

/-! # Shell support and mass of the two radial extensions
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

open Moat.Cloud Moat.Axial Moat.Receiver Moat.Mirror
variable {x z H δ w m β u c b : ℝ} {N : ℕ} {ψ : Wave (Site L)} {Z : Finset (Site L)}
    {Q : Bool → J → Site L → ℝ} {e : Bool → Site L → ℝ}
    {θ : ℝ} {I : Type} [Fintype I] [Nonempty I] {i₀ i₁ i₂ i₃ : I}
open Moat.Dual Moat.LocalTest
variable {y : Site L} {o : Bool} {K : Type} [Fintype K]
    {V : Site L → Bool × K → Op I (Site L)} {P : Bool → K → Site L → ℝ}
    {E : Type} [Fintype E] {F : Bool × K → Site L → ℝ}
    {g : Site L → ℝ} {a s : ℝ}
open Moat.Aperture Moat.Across
variable {y₀ y₁ : Site L} {Y W : Finset (Site L)} {f : Site L → ℝ}
    {F₀ : K → Site L → ℝ} {R D : ℝ}
open Moat.Localized
variable {X : Type} [Fintype X]
    {v₀ : J → Site L → Wave (Space I (Site L))} {G : Site L → E → Space I (Site L) → ℂ}
    {κ : Site L → ℝ} {H₀ : Site L → Space I (Site L) → ℂ}
local notation "𝓚" => Cloud.K W (thick L r)
open Moat.Guard Moat.Valve
variable {F₁ : Site L → Space I (Site L) → ℂ}
    {u₀ : J → Site L → Wave (Space I (Site L))}
    {J₀ : Type} [Fintype J₀] {R₀ : Site L → J₀ → Space I (Site L) → ℂ}
variable {U : J → Site L → ℝ} {i j l h : I} {φ : Space I (Site L) → ℂ}
    {B₀ : Site L → ℝ} {v₁ : Wave (Space I (Site L))}
variable {T : Bool → Mirror.Test I L} {P₀ : Mirror.Test I L}
variable {χ : Site L → ℝ} {Z₀ : Finset (Site L)} {n : I} {τ ε : ℝ}
    {V' : Site L → Bool × K → Op I (Site L)} {e₀ : E → Site L → ℝ}
    {F₀' : Bool × K → Site L → ℝ} {A₁ A₂ : Mirror.Test I L}
variable {Q₀ : Bool → J₀ → Site L → ℝ}
local notation "𝒵" => pieces L r
open Moat.Escort
def outer (θ τ t : ℝ) (k : Site L) := Axial.core θ t k-Axial.core θ τ k

theorem core_off (hk : k ∉ shell L t) (θ : ℝ) : Axial.core θ t k = 0 := by
  simp [Axial.core,Axial.cap,cut,hk]

theorem core_low (ht : t < δ) (θ : ℝ) (k : Site L) (hk : δ ≤ height k) :
    Axial.core θ t k = 0 :=
  core_off (fun h => ht.not_ge (hk.trans (mem_shell.mp h))) _

theorem outer_live (hτ : τ ≤ t) (hk : outer θ τ t k ≠ 0) : k ∈ shell L t := by
  by_contra h
  have hh : k ∉ shell L τ := fun h' => h (shell_mono L hτ h')
  exact hk (by rw [outer,core_off h,core_off hh,sub_zero])

theorem outer_unit (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4) (hτ : τ ≤ t) (ht : t ≤ 1/4)
    (k : Site L) : |outer θ τ t k| ≤ 1 := by
  have h₁ := core_unit hθ hθ' ht k
  have h₂ := core_unit hθ hθ' (hτ.trans ht) k
  rw [outer,abs_le]
  constructor <;> linarith

theorem outer_mass (h : State .hard N ψ)
    (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4) (hτ : τ ≤ t) (ht : t ≤ 1/4) :
    Spectral.mass ψ (outer θ τ t) + Spectral.mass ψ (Axial.core θ τ) ≤ N := by
  rw [Spectral.mass,Spectral.mass,←sum_add_distrib,←mode_mass h]
  refine sum_le_sum fun k _ => ?_
  have hh := core_unit hθ hθ' ht k
  rw [←add_mul]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  have he := pow_le_one₀ hh.1 hh.2 (n:=2)
  by_cases hk : k ∈ shell L τ
  · have hp : Axial.core θ τ k = Axial.core θ t k := by
      simp [Axial.core,Axial.cap,cut,hk,shell_mono L hτ hk]
    simpa [outer,hp] using he
  simpa [outer,core_off hk] using he

theorem scarf_low (hτ : τ ≤ u) (hu : u < δ) (Z : Finset (Site L)) (θ β : ℝ) :
    Receiver.inside δ (parts Z (scarf θ τ u β)) := by
  intro j k hk
  have ht : k ∉ shell L u := fun h => hu.not_ge (hk.trans (mem_shell.mp h))
  have ht' : k ∉ shell L τ := fun h => ht (shell_mono L hτ h)
  simp [parts,Axial.list,scarf,Axial.cap,cut,ht,ht']

theorem clip_apart (hθ : 0 < θ) (hθ' : 2*θ ≤ 1/4) (ht : t ≤ 1/4)
    (Z : Finset (Site L)) :
    Receiver.disjoint (clip Z θ t) := by
  intro o o' ho j j' k
  change Axial.cap θ t o k * Axial.pair Z j k * (Axial.cap θ t o' k * Axial.pair Z j' k) = 0
  rcases cap_disjoint hθ hθ' ht k with h|h <;>
    cases o <;> cases o' <;> simp_all

end Twin
end Moat
