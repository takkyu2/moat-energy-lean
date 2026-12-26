module

public import Moat.ConduitPass

/-! # Commuting the modulation through a bounded two-body observable
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Conduit
open Moat.Chords Moat.Patchwork
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Receiver Moat.Ascent Moat.Mirror Moat.Cloud Moat.Spectral
variable {α c b ε β δ R₁ R₂ D Λ B₀ : ℝ}

open Moat.Cutback

variable {x z a h E M P G : ℝ} {N : ℕ} {ψ : Wave (Site L)}
    {I K H : Type} [Fintype I] [Nonempty I] [Fintype K] [Fintype H]
    {T U : Bool → Mirror.Test I L} {V : Site L → Bool × K → Op I (Site L)}
    {σ f g : Site L → ℝ} {S : Bool → Site L → ℝ}
open Moat.Dual Moat.Axial Moat.Localized
variable {Z Y W : Finset (Site L)} {θ u w s a₀ : ℝ} {χ μ : Site L → ℝ}
    {P : Bool → K → Site L → ℝ} {V' : Site L → Bool × K → Op I (Site L)}
    {M M' : Site L → Bool × Label L → Op I (Site L)}


omit [Nonempty I] in
theorem low_add (σ : Site L → ℝ) (r : ℝ) (μ g f : Site L → ℝ) (S : Bool → Site L → ℝ)
    (T U : Bool → Mirror.Test I L) (ψ : Wave (Site L)) :
    Sieve.near σ r μ g f S (T+U) ψ = Sieve.near σ r μ g f S T ψ +
      Sieve.near σ r μ g f S U ψ := by
  simp only [Sieve.near,bill,Pi.add_apply,Sill.atom_add,mul_add,sum_add_distrib]

omit [Nonempty I] in
theorem two_equal (hc : ∀ o k q, σ (k+q) ≠ 0 →
      Spectral.atom ψ (tag r (T o)) k q = Spectral.atom ψ (tag r (U o)) k q)
    (f g μ : Site L → ℝ) (S : Bool → Site L → ℝ) :
    Sill.target σ r f T ψ = Sill.target σ r f U ψ ∧
    Sieve.near σ r μ g f S T ψ = Sieve.near σ r μ g f S U ψ := by
  simp only [Sill.target,Record.P,rank,Sieve.near,bill,Sieve.atom]
  constructor <;> refine sum_congr rfl fun o _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun q _ => ?_ <;> by_cases hh : σ (k+q) = 0
  · simp [hh]
  · rw [hc o k q hh]
  · simp [hh]
  rw [hc o k q hh]

def errorTest (r : ℝ) (i j : I) (Z : Finset (Site L)) (θ t u : ℝ) (χ : Site L → ℝ)
    (M M' : Site L → Bool × Label L → Op I (Site L)) :=
  Sill.give r j (Beacon.extension Z θ t u) M + smear χ (Beacon.whole r i j Z θ t u M')

theorem coincide (hr : 1 < r) (hz : Pane.Frame a Z) (hw : (∀ k, gap k 0 ≤ 2*D → χ k = 1))
    (hb : 0 ≤ b) (hh : 2*b+28*a ≤ D) (hk : gap (k+q) 0 ≤ b)
    (i j : I) (θ t u : ℝ) (M M' : Site L → Bool × Label L → Op I (Site L))
    (o : Bool) (ψ : Wave (Site L)) :
    let T := Beacon.mainTest r i Z θ t M
    let U := errorTest r i j Z θ t u χ M M'
    Spectral.atom ψ (tag r (Beacon.whole r i j Z θ t u (M+modulate χ center M') o)) k q =
      Spectral.atom ψ (tag r ((T+U) o)) k q := by
  dsimp only
  rw [whole_add,errorTest,←add_assoc]
  simp only [Pi.add_apply,Sill.atom_add,returned hr hz hw hb hh hk]
  rw [Beacon.whole,Pi.add_apply,Sill.atom_add]

end Conduit
end Moat
