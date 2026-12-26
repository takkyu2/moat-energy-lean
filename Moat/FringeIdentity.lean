module

public import Moat.FringeCut

/-! # An exact identity for all symmetric pair signals
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fringe
open Moat.Chords Moat.Mirror Moat.Spectral
variable {L N : ℕ} [NeZero L] {k q p : Site L} {Z S R : Finset (Site L)}
    {x z α t u a b r d A M C : ℝ} {ψ : Wave (Site L)} {f g : Site L → ℝ}

variable {K : Square L} {β ε δ ρ : ℝ}


open Moat.Belt

theorem reverse (hs : Spectral.Symmetric K) (F : Square L) :
    bill K (fun k q => F q k) = bill K F := by
  rw [bill,bill,sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun q _ => by rw [hs k q]

theorem balance {F H : Square L} (hs : Spectral.Symmetric K)
    (hh : ∀ k q, F k q + H k q + H q k = g k*g q) :
    bill K (rank f f) + bill K F + 2*bill K H + 2*bill K (rank g f) +
      bill K (rank (fun k => 1-f k-g k) (fun _ => 1)) +
      bill K (rank (fun k => 1-f k-g k) (fun k => f k+g k)) =
        bill K (fun _ _ => 1) := by
  rw [two_mul,two_mul]
  conv => lhs;lhs;lhs;rhs;rhs;rw [←reverse hs]
  conv => lhs;lhs;lhs;lhs;rhs;rhs;rw [←reverse hs]
  conv => lhs;rhs;rw [←reverse hs]
  simp only [bill,←sum_add_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun q _ => ?_
  simp only [rank]
  linear_combination K k q * hh k q

theorem identity (hs : Spectral.Symmetric K) (he : 0 < ε) (hd : 0 < δ) (hρ : 1 ≤ ρ)
    (N : ℕ) (β : ℝ) :
    let m := center (L:=L) N ε δ β
    let n := total (L:=L) N ε δ β
    let o := outer (L:=L) N ε δ β
    bill K (rank m m) + bill K (mask N ε δ β ρ) + 2*bill K (tail N ε δ β ρ) +
      2*bill K (rank n m) + bill K (rank o (fun _ => 1)) +
      bill K (rank o (fun k => 1-o k)) = bill K (fun _ _ => 1) := by
  intro m n o
  have hx : (fun k => 1-m k-n k) = o := by
    funext k
    change 1-center N ε δ β k - total N ε δ β k = outer N ε δ β k
    linarith only [cut_eq N ε δ β k]
  have hy : (fun k => m k+n k) = (fun k => 1-o k) := by
    funext k
    linarith only [show m k + n k + o k = 1 from cut_eq N ε δ β k]
  have hh := balance (f:=m) (g:=n) hs (Belt.split he hd hρ N β)
  rw [hx,hy] at hh
  exact hh

theorem killed {I J : Type} [Fintype I] [Fintype J] (h : Fits .hard ψ)
    (r : ℝ) (U : Site L → J → ℝ) (T : Site L → J → Op I (Site L)) :
    bill (Orbit.line r U T ψ) (fun _ _ => 1) = 0 := by
  simp only [bill,Orbit.line,one_mul]
  conv => lhs;arg 2;ext k;rw [sum_comm]
  rw [sum_comm]
  exact sum_eq_zero fun j _ => kill_bill h _ (fun p => U p j)

end Fringe
end Moat
