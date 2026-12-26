module

public import Moat.TrellisRect

/-! # Separating the two exterior rectangles from the weighted central square
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Trellis
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {F : Site L → Site L → J → ℝ} {i : J}
open Moat.Track
variable {H : ℕ} {Z S R : Finset (Site L)}
open Moat.Spectral Moat.Dual Moat.Localized
variable {Y : Finset (Site L)} {U : Site L → J → ℝ}
    {W : Site L → Site L → J → ℝ} {a b D : ℝ}
variable {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)}
    {M : Family L Unit J} {h E G : ℝ}
open Moat.Cloud
variable {X Y' : VectorMask L Unit J} {u τ T K ρ : ℝ} {j m n : ℕ}


open Moat.Patchwork

variable {P : Square L} {f g ξ φ : Site L → ℝ}
open Moat.Across

def joint (φ ξ : Site L → ℝ) : Square L :=
  fun k q => φ k * φ q * (1-ξ k * ξ q)

def rest (ξ : Site L → ℝ) : Square L :=
  fun k q => -(ξ k * ξ q)

def omitLeg (φ : Site L → ℝ) := fun k => 1-φ k

theorem expand (hx : ∀ k, ξ k ≠ 1 → φ k = 1) (k q : Site L) :
    joint φ ξ k q + rank (omitLeg φ) (omitLeg ξ) k q +
      rank (omitLeg φ) (omitLeg ξ) q k = 1+rest ξ k q := by
  simp only [joint,rest,rank,omitLeg]
  by_cases hk : ξ k = 1 <;> by_cases hq : ξ q = 1
  · rw [hk,hq];ring
  · rw [hk,hx q hq];ring
  · rw [hx k hk,hq];ring
  · rw [hx k hk,hx q hq];ring

theorem total_identity (hk : Spectral.Symmetric P) (h₀ : rect P univ univ = 0)
    (hx : ∀ k, ξ k ≠ 1 → φ k = 1) :
    bill P (joint φ ξ) + 2*bill P (rank (omitLeg φ) (omitLeg ξ)) = bill P (rest ξ) := by
  let H := rank (omitLeg φ) (omitLeg ξ)
  have he : bill P H = bill P (fun k q => H q k) := by
    rw [bill,bill,sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun k _ => by rw [hk]
  change bill P (joint φ ξ) + 2*bill P H = _
  rw [two_mul,←add_assoc]
  conv_lhs => rhs;rw [he]
  unfold H
  rw [←zero_add (bill P (rest ξ)),←h₀,bill,bill,bill,bill,rect]
  simp only [←sum_add_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun q _ => ?_
  rw [←add_mul,←add_mul,expand hx,add_mul,one_mul]

theorem mask_identity (P : Square L) (φ ξ : Site L → ℝ) :
    bill P (joint φ ξ) = bill P (rank φ φ) - bill P (rank (φ*ξ) (φ*ξ)) := by
  simp only [bill,rank,Pi.mul_apply,joint,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem gap_bill (ψ : Wave (Site L)) (M : Family L Unit J) (X Y' : VectorMask L Unit J)
    (P : Square L) :
    bill (bundle ψ M (X-Y')) P = bill (bundle ψ M X) P - bill (bundle ψ M Y') P := by
  simp only [bill,bundle,Pi.sub_apply,sub_mul,sum_sub_distrib,mul_sub]

theorem cut_eq {a : ℝ} (hf : ∀ k, f k ≠ 0 → height k ≤ a) :
    cut (shell L a) f = f := by
  funext k
  rw [cut]
  split
  · rfl
  next he => exact (not_ne_iff.mp fun h => he (mem_shell.mpr (hf _ h))).symm

end Trellis
end Moat
