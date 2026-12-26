module

public import Moat.AegisFree

/-! # Independent private copy used only in the local resolvent
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Aegis

open Moat.Spectral Moat.Mirror Moat.Guard
variable {L : ℕ} [NeZero L] {X I : Type} [Fintype X] [Fintype I]
    {S : Finset (Site L)} {a b r : ℝ}

open Moat.Color
variable [Nonempty I] {i j l : I}

def twin (r : ℝ) (i j : I) (S : Finset (Site L)) :=
  echo (privateMode r i) (privateMode r j) S

theorem twin_gram (hr : 1 < r) (h : i ≠ j) (S : Finset (Site L)) :
    Cradle.Canon (twin r i j S) (fee I r/2) := by
  have he (k : I) (f g : Site L → ℂ) :
      overlap (privateMode r k f) (privateMode r k g) =
      (2*((fee I r/2 : ℝ):ℂ))*overlap f g := by
    rw [private_gram hr]
    push_cast
    ring
  exact echo_gram (he i) (he j) (Mirror.separate h r) S

theorem twin_lower (hr : 1 < r) (i j : I) (S : Finset (Site L)) (x : Site L)
    (ψ : Wave (Site L)) :
    lower (twin r i j S x) (record I r ψ) = record I r (lower (packet (high S) x) ψ) :=
  echo_lower (record I r) ψ (fun f => private_lower hr i f ψ)
    (fun f => private_lower hr j f ψ) S x

omit [Nonempty I] in
theorem twin_hidden (r : ℝ) (i j : I) (S : Finset (Site L)) (x : Site L) :
    hidden r (twin r i j S x) := by
  intro z hz
  rw [twin,echo,overlap_half,hz i,hz j,add_zero,mul_zero]

omit [Nonempty I] in
theorem twin_apart (h : i ≠ l) (h' : j ≠ l) (r : ℝ) (S : Finset (Site L))
    (x : Site L) (f : Site L → ℂ) :
    overlap (twin r i j S x) (privateMode r l f) = 0 := by
  rw [twin,echo,half_overlap,Mirror.separate h,Mirror.separate h',add_zero,mul_zero]

theorem joint (hr : 1 < r) (i j : I) (S : Finset (Site L)) (x : Site L)
    (ψ : Wave (Site L)) :
    lower (main I r S x) (record I r ψ) = lower (twin r i j S x) (record I r ψ) := by
  rw [main_lower I hr,twin_lower hr]

end Aegis
end Moat
