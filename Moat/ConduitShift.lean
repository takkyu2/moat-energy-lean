module

public import Moat.ConduitJoint

/-! # Localizing a third annihilation at the sum of the two external frequencies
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


theorem product (k q p y : Site L) (z : ℂ) :
    plane k y*plane q y*(z*plane p y) = (z/(L:ℂ)^2)*plane (k+q+p) y := by
  rw [product_plane,mul_left_comm _ z,div_mul_eq_mul_div,product_plane]
  ring

def leg3 (r : ℝ) (I : Type) [Fintype I] (ψ : Wave (Site L)) (g : Site L → ℝ)
    (k q p : Site L) :=
  (g p/(L:ℂ)^2) • record I r (mode p (mode q (mode k ψ)))

omit [Nonempty I] in
theorem triple (r : ℝ) (I : Type) [Fintype I] (ψ : Wave (Site L)) (g : Site L → ℝ)
    (k q y : Site L) :
    record I r (Moat.lower (packet g y) (leg ψ y k q)) =
      ∑ p, plane (k+q+p) y • leg3 r I ψ g k q p := by
  simp only [leg,map_smul,packet_apply,smul_sum,map_sum,leg3,smul_smul]
  exact sum_congr rfl fun p _ => by rw [product,mul_comm _ (plane (k+q+p) y)]

theorem transform (hr : 1 < r) (i : I) (P : Bool → K → Site L → ℝ)
    (V : Site L → Bool × K → Op I (Site L))
    (o : Bool) (ψ : Wave (Site L)) (k q : Site L) :
    Spectral.atom ψ (tag r (Sill.give r i P V o)) k q =
      ∑ j, ∑ p, (⟪fourier (fun y => V y (o,j) (record I r ψ)) (k+q+p),
        leg3 r I ψ (P o j) k q p⟫_ℂ).re := by
  rw [Mirror.pair]
  simp only [Sill.give,LinearMap.sum_apply,LinearMap.comp_apply,sum_inner,Complex.re_sum,
    raise_adj,port,private_lower hr,triple]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [fourier,inner_sum,sum_inner,inner_smul_left,inner_smul_right,
    starRingEnd_self_apply,Complex.re_sum]
  exact sum_comm

def modulate (χ : Site L → ℝ) (c : K → Site L)
    (V : Site L → Bool × K → Op I (Site L)) (y : Site L) (j : Bool × K) :=
  Sieve.filterTest (fun p => χ (p-c j.2)) (fun v => V v j) y

theorem preserve_atom (hr : 1 < r) (i : I) (c : K → Site L)
    (V : Site L → Bool × K → Op I (Site L))
    (o : Bool) (ψ : Wave (Site L)) (k q : Site L)
    (h : ∀ j p, P o j p ≠ 0 → χ (k+q+p-c j) = 1) :
    Spectral.atom ψ (tag r (Sill.give r i P (modulate χ c V) o)) k q =
    Spectral.atom ψ (tag r (Sill.give r i P V o)) k q := by
  rw [transform hr,transform hr]
  refine sum_congr rfl fun j _ => sum_congr rfl fun p _ => ?_
  by_cases hp : P o j p = 0
  · simp [leg3,hp]
  simp only [modulate,Sieve.filter_apply,Sieve.hat_smooth,h j p hp,Complex.ofReal_one,one_smul]

end Conduit
end Moat
