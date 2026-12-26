module

public import Moat.BowerSplit

/-! # Exact exchange through the smoothed total filter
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

theorem move (hd : 1 < d) (i j : I) (ψ : Wave (Site L)) (T : Mirror.Test I L)
    (X : Finset (Site L)) (z : ℕ) (Z Y W : Finset (Site L)) (f g m : Site L → ℝ) :
    P ψ (Sieve.mask (Vane.window X z Z Y W) (tag d (Reed.put d i f T))) g m =
      ∑ k, P ψ (tag d (Reed.put d j (back X z Z Y W m k) T)) f (Screen.front Z g k) := by
  simp_rw [←Reed.exchange hd i j ψ T f]
  simp only [P,bill,rank,Sieve.atom]
  rw [sum_comm (f:=fun k x => ∑ q, Screen.front Z g k x * back X z Z Y W m k q *
    Spectral.atom ψ (tag d (Reed.put d i f T)) x q)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [←sum_mul,←split]
  ring

theorem into (hd : 1 < d) (hc : 0 < c) (i j l : I) (ψ : Wave (Site L)) (T : Mirror.Test I L)
    (X : Finset (Site L)) (z : ℕ) (Z Y W : Finset (Site L)) (f g m n : Site L → ℝ) :
    P ψ (Sieve.mask (Vane.window X z Z Y W) (tag d (Reed.put d i f T+Reed.put d j g T))) m n =
      c * Localized.line (Reed.family d l c (back X z Z Y W n) T) ψ (f+g) (Screen.front Z m) := by
  have h₀ : ∀ k q, Spectral.atom ψ (Sieve.mask (Vane.window X z Z Y W)
      (tag d (Reed.put d i f T+Reed.put d j g T))) k q =
      Spectral.atom ψ (Sieve.mask (Vane.window X z Z Y W) (tag d (Reed.put d i f T))) k q +
      Spectral.atom ψ (Sieve.mask (Vane.window X z Z Y W) (tag d (Reed.put d j g T))) k q := by
    intro k q
    rw [Sieve.atom,Sill.atom_add,Sieve.atom,Sieve.atom,mul_add]
  conv => lhs;unfold P bill;simp only [h₀,mul_add,sum_add_distrib]
  change P ψ (Sieve.mask _ (tag d (Reed.put d i f T))) m n +
    P ψ (Sieve.mask _ (tag d (Reed.put d j g T))) m n = _
  rw [move hd i l,move hd j l,←sum_add_distrib,Localized.line,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [←P_add,Screen.P_divided hc]
  rfl

end Bower
end Moat
