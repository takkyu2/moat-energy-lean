module

public import Moat.CoralSpread
public import Moat.HazelPrice
public import Moat.EscortList

/-! # A two-vector inequality for the angular sum
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Coral
open Moat.Chords Moat.Shear Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k p P q : Site L}
    {w t r η θ α B a b x y u v d δ : ℝ}
local notation "𝑉" => volume L
local notation "𝒔" => Chords.s (L:=L)
local notation "𝒄" => Chords.c (L:=L)
local notation "𝒈" => Tariff.band (L:=L)


open Moat.Fiber Moat.Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : Skein.Input L Bool E} {μ σ : Site L → ℝ} {H : Bool → Site L → ℝ}

omit [InnerProductSpace ℂ E] in
theorem sq_add (u v : E) : ‖u+v‖^2 ≤ 2*(‖u‖^2+‖v‖^2) := by
  linarith only [Escort.young (by norm_num : (0:ℝ) < 1) u v]

theorem mul_norm_sq (c : ℝ) (v : E) : ‖(c:ℂ) • v‖^2 = c^2*‖v‖^2 := by
  rw [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem mix (hd : 0 < δ) (hy : δ/20000 ≤ y) (f : Bool → ℝ)
    (h : ∀ i, |f i - y| ≤ 1200*η) (v : Bool → E) :
    δ^2*‖∑ i, v i‖^2 ≤ 10^9*‖∑ i, (f i:ℂ) • v i‖^2 +
      10^16*η^2*(∑ i, ‖v i‖^2) := by
  have h₀ (i : Bool) : ‖((y-f i:ℝ):ℂ) • v i‖^2 ≤ (1200*η)^2*‖v i‖^2 := by
    rw [mul_norm_sq,←sq_abs (y-f i),abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h i) 2) (sq_nonneg _)
  have h₁ : ‖∑ i, ((y-f i:ℝ):ℂ) • v i‖^2 ≤ 2*(1200*η)^2*(∑ i, ‖v i‖^2) := by
    simp only [Fintype.sum_bool]
    apply (sq_add _ _).trans
    linarith only [h₀ false,h₀ true]
  have he : (y:ℂ) • (∑ i, v i) =
      (∑ i, (f i:ℂ) • v i) + ∑ i, ((y-f i:ℝ):ℂ) • v i := by
    simp only [smul_sum,←sum_add_distrib,Complex.ofReal_sub,sub_smul,add_sub_cancel]
  have hh : y^2*‖∑ i, v i‖^2 ≤ 2*(‖∑ i, (f i:ℂ) • v i‖^2 +
      ‖∑ i, ((y-f i:ℝ):ℂ) • v i‖^2) := by
    rw [←mul_norm_sq,he]
    exact sq_add _ _
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hy 2)
    (sq_nonneg ‖∑ i, v i‖)
  linarith only [hh,h₂,h₁,sq_nonneg ‖∑ i, (f i:ℂ) • v i‖,
    show 0 ≤ η^2*(∑ i, ‖v i‖^2) by positivity]

end Coral
end Moat
