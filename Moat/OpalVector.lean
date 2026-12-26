module

public import Moat.CoralMix

/-! # Recovering each component from an angular sum and a second linear combination
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Opal
open Moat.Chords Moat.Shear Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k p P q : Site L}
    {w t r η θ α B a b x y u v d δ : ℝ}
local notation "𝑉" => volume L
local notation "𝒔" => Chords.s (L:=L)
local notation "𝒄" => Chords.c (L:=L)
local notation "𝒈" => Tariff.band (L:=L)


open Moat.Coral Moat.Fiber Moat.Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : Skein.Input L Bool E} {μ σ : Site L → ℝ} {H : Bool → Site L → ℝ}
local notation "𝑯" => Stem.mean μ (Tariff.low α B w)

theorem recover (hd : 0 < δ) (f : Bool → ℝ)
    (he : δ/10^6 ≤ f false-f true) (hb : ∀ i, |f i| ≤ 4)
    (v : Bool → E) (o : Bool) :
    δ^2*‖v o‖^2 ≤ 10^14*(‖∑ i, (f i:ℂ) • v i‖^2+‖∑ i, v i‖^2) := by
  let U := ∑ i, (f i:ℂ) • v i
  let V := ∑ i, v i
  have ha : ((f o-f (!o):ℝ):ℂ) • v o = U + (-((f (!o)):ℂ)) • V := by
    cases o <;> simp only [Bool.not_false,Bool.not_true,U,V,Fintype.sum_bool,
      smul_add,Complex.ofReal_sub,sub_smul,neg_smul] <;> abel
  have hd' : (δ/10^6)^2 ≤ (f o-f (!o))^2 := by
    have h₁ := pow_le_pow_left₀ (by positivity) he 2
    cases o
    · exact h₁
    simp only [Bool.not_true]
    rwa [sub_sq_comm]
  have h₁ := sq_add U (-((f (!o)):ℂ) • V)
  rw [←ha,mul_norm_sq,neg_smul,norm_neg,mul_norm_sq] at h₁
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hb (!o)) 2
  rw [sq_abs] at h₂
  change δ^2*‖v o‖^2 ≤ 10^14*(‖U‖^2+‖V‖^2)
  linarith only [h₁,mul_le_mul_of_nonneg_right hd' (sq_nonneg ‖v o‖),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖V‖),sq_nonneg ‖V‖,sq_nonneg ‖U‖]

end Opal
end Moat
