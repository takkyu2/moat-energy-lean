module

public import Moat.IrisResult
public import Moat.FluxParseval

/-! # Contraction of both trimer labels at fixed outgoing momentum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Lagoon
open Moat.Chords Moat.Axial Moat.Mirror Moat.Flux
variable {L : ℕ} [NeZero L] {I J H E : Type} [Fintype I] [Fintype J] [Fintype H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {k v P ζ : Site L} {r d a A B C δ : ℝ} {Z : Finset (Site L)}
    {W : Site L → J × H → ℝ} {Q : J → H → Site L → ℝ}
    {M : Site L → Site L → Bool × Label L → ℝ}
    {V : Site L → Bool × Label L → Op I (Site L)} {ψ : Wave (Site L)}
local notation "𝑿" => Wave (Space I (Site L))
variable {Y : Bool → Site L → Wave (Space I (Site L))} {z : Bool → Site L → ℝ}
local notation "𝑽" => volume L

omit [NeZero L] in
theorem contract (W : Site L → J × H → ℝ) (Q : J → H → Site L → ℝ)
    (P v : Site L) (h : ∀ j, ∑ i, Q j i v ^ 2 ≤ B) :
    (∑ j, collapse W Q P v j ^ 2) ≤ (∑ i, W P i ^ 2)*B := by
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_le_sum fun j _ => ?_
  unfold collapse
  exact (sum_mul_sq_le_sq_mul_sq ..).trans
    (mul_le_mul_of_nonneg_left (h j) (sum_nonneg fun _ _ => sq_nonneg _))

theorem dual (f : J → ℝ) (u : J → E) :
    ‖∑ j, (f j:ℂ) • u j‖^2 ≤ (∑ j, f j^2)*∑ j, ‖u j‖^2 := by
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using Skein.dot (fun j => (f j:ℂ)) u

def value (M : Site L → Site L → Bool × Label L → ℝ) (Z : Finset (Site L))
    (ζ v : Site L) (o : Bool) :=
  ∑ j, M (ζ-v) v (o,j)*Axial.pair Z j ζ

def combine (z : Bool → ℝ) (Y : Bool → Site L → E) (ζ : Site L) :=
  ∑ o, (z o:ℂ) • fourier (Y o) ζ

def test (Z : Finset (Site L)) (Y : Bool → Site L → E) (ζ : Site L)
    (j : Bool × Label L) :=
  (Axial.pair Z j.2 ζ:ℂ) • fourier (Y j.1) ζ

theorem resolve (M : Site L → Site L → Bool × Label L → ℝ) (Z : Finset (Site L))
    (Y : Bool → Site L → E) (ζ v : Site L) :
    combine (value M Z ζ v) Y ζ =
    ∑ j, (M (ζ-v) v j:ℂ) • test Z Y ζ j := by
  simp only [combine,value,test,Complex.ofReal_sum,Complex.ofReal_mul,sum_smul,smul_smul,
    Fintype.sum_prod_type (α₁:=Bool)]

def excess (d a : ℝ) (Z : Finset (Site L)) (Y : Bool → Site L → 𝑿)
    (V : Site L → Bool × Label L → Op I (Site L)) (ψ : Wave (Site L))
    (ζ : Site L) (j : Bool × Label L) :=
  ((2*a:ℝ):ℂ) • modes (incoming d V ψ) ζ j - test Z Y ζ j

theorem excess_sum (d a : ℝ) (Z : Finset (Site L)) (Y : Bool → Site L → 𝑿)
    (V : Site L → Bool × Label L → Op I (Site L)) (ψ : Wave (Site L)) :
    (∑ ζ, ∑ j, ‖excess d a Z Y V ψ ζ j‖^2) =
    ∑ o, Maple.residual Z (Onyx.line d a V ψ o) (Y o) := by
  simp only [Maple.residual,Onyx.line,fourier,excess,modes,incoming,test,
    smul_sum,smul_comm ((2*a:ℝ):ℂ),Fintype.sum_prod_type (α₁:=Bool)]
  exact sum_comm

end Lagoon
end Moat
