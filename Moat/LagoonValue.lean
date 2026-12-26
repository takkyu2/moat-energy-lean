module

public import Moat.LagoonSlice

/-! # A trimer source estimate with a scalar error on each occupied axis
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

def observe (d a : ℝ) (M : Site L → Site L → Bool × Label L → ℝ)
    (V : Site L → Bool × Label L → Op I (Site L)) (ψ : Wave (Site L))
    (ζ v : Site L) :=
  ((4*a:ℝ):ℂ) • source M (incoming d V ψ) (ζ-v) v

theorem identify (d a : ℝ) (Z : Finset (Site L)) (Y : Bool → Site L → 𝑿)
    (M : Site L → Site L → Bool × Label L → ℝ)
    (V : Site L → Bool × Label L → Op I (Site L)) (ψ : Wave (Site L))
    (ζ v : Site L) :
    observe d a M V ψ ζ v - combine (fun o => 2*value M Z ζ v o) Y ζ =
      ∑ j, ((2*M (ζ-v) v j:ℝ):ℂ) • excess d a Z Y V ψ ζ j := by
  have hh : combine (fun o => 2*value M Z ζ v o) Y ζ =
      (2:ℂ) • combine (value M Z ζ v) Y ζ := by
    simp only [combine,smul_sum,Complex.ofReal_mul,Complex.ofReal_ofNat,smul_smul]
  rw [hh,resolve,observe,source,sub_add_cancel,smul_sum,smul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [excess,smul_sub,smul_smul,smul_smul,smul_smul]
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 2
  ring

theorem compare (Y : Bool → Site L → E) (ζ : Site L) (u b : Bool → ℝ)
    (h : ∀ o, fourier (Y o) ζ ≠ 0 → |u o-b o| ≤ δ) :
    ‖combine u Y ζ - combine b Y ζ‖^2 ≤ 2*δ^2*∑ o, ‖fourier (Y o) ζ‖^2 := by
  let f := fun o => if fourier (Y o) ζ = 0 then 0 else u o-b o
  have he : combine u Y ζ - combine b Y ζ = ∑ o, (f o:ℂ) • fourier (Y o) ζ := by
    rw [combine,combine,←sum_sub_distrib]
    refine sum_congr rfl fun o _ => ?_
    by_cases ho : fourier (Y o) ζ = 0 <;> simp [f,ho,sub_smul]
  have hs (o) : f o^2 ≤ δ^2 := by
    dsimp only [f]
    split
    · simpa using sq_nonneg δ
    next ho => exact sq_le_sq.mpr ((h o ho).trans (le_abs_self _))
  rw [he]
  refine (dual f (fun o => fourier (Y o) ζ)).trans ?_
  exact mul_le_mul_of_nonneg_right (by rw [Fintype.sum_bool];linarith only [hs true,hs false])
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem single (hm : ∑ j, M (ζ-v) v j^2 ≤ C)
    (h : ∀ o, fourier (Y o) ζ ≠ 0 → |2*value M Z ζ v o-z o v| ≤ δ)
    (d a : ℝ) (V : Site L → Bool × Label L → Op I (Site L)) (ψ : Wave (Site L)) :
    ‖observe d a M V ψ ζ v - combine (fun o => z o v) Y ζ‖^2 ≤
    8*C*(∑ j, ‖excess d a Z Y V ψ ζ j‖^2)+4*δ^2*(∑ o, ‖fourier (Y o) ζ‖^2) := by
  let b := combine (fun o => 2*value M Z ζ v o) Y ζ
  have hh : ‖observe d a M V ψ ζ v-b‖^2 ≤ 4*C*∑ j, ‖excess d a Z Y V ψ ζ j‖^2 := by
    dsimp only [b]
    rw [identify]
    refine (dual _ _).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    simp only [mul_pow,←mul_sum]
    linarith only [hm]
  have hd := Coral.sq_add (observe d a M V ψ ζ v-b) (b-combine (fun o => z o v) Y ζ)
  rw [sub_add_sub_cancel] at hd
  linarith only [hd,hh,Lagoon.compare Y ζ _ _ h]

end Lagoon
end Moat
