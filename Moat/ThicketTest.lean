module

public import Moat.ThicketList

/-! # Polarization and cost of the sum of the two witnesses
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Thicket
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral Moat.SpanPair
open Moat.Dual Moat.Localized Moat.Aperture Moat.Prism Moat.Record Moat.Fan
open Moat.Ladder Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q z i l : Site L}
    {Z Y S R D : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {M : Family L Unit (Site L)} {T : Tag L}


variable {o e : Bool} {α₀ β ρ ξ Λ₀ : ℝ} {W : Finset (Site L)}

open Moat.Mirror
variable {I : Type} [Fintype I] [Nonempty I]
    {T₀ T₁ T₂ : Bool → Mirror.Test I L} {σ : Site L → ℝ}
    {U : Tag L}

def joint (a : ℝ) (T₁ : Bool → Mirror.Test I L) := tag a (T₁ true) + tag a (T₁ false)

omit [Nonempty I] in
theorem readout (ψ : Wave (Site L)) (a : ℝ) (T₁ : Bool → Mirror.Test I L)
    (f g : Site L → ℝ) : Axial.readout a T₁ f g ψ = P ψ (joint a T₁) f g := by
  simp only [Axial.readout,Fintype.sum_bool,joint,P,bill,Spectral.atom,Pi.add_apply,
    LinearMap.add_apply,inner_add_left,Complex.add_re,sum_add_distrib,mul_add]

omit [Nonempty I] in
theorem masked (ψ : Wave (Site L)) (σ : Site L → ℝ) (a : ℝ) (T₁ : Bool → Mirror.Test I L)
    (f g : Site L → ℝ) :
    P ψ (Sieve.mask σ (joint a T₁)) f g =
      ∑ o, P ψ (Sieve.mask σ (tag a (T₁ o))) f g := by
  simp only [Fintype.sum_bool,joint,P,bill,Sieve.atom]
  simp only [Spectral.atom,Pi.add_apply,LinearMap.add_apply,inner_add_left,Complex.add_re,
    sum_add_distrib,mul_add]

omit [Nonempty I] in
theorem polar (he : ∀ f, Sill.target σ a f T₁ ψ = Sill.target σ a f T₂ ψ)
    (f g : Site L → ℝ) :
    P ψ (Sieve.mask σ (joint a T₁)) f g = ∑ o, P ψ (Sieve.mask σ (tag a (T₂ o))) f g := by
  have h (u : Site L → ℝ) : P ψ (Sieve.mask σ (joint a T₁)) u u =
      P ψ (Sieve.mask σ (joint a T₂)) u u := by
    rw [masked,masked]
    exact he u
  have hh := h (f+g)
  simp only [P_add,P_add_right,P_swap ψ _ g f] at hh
  rw [←masked]
  linarith only [hh,h f,h g]

theorem limited (ha : 1 < a) (hi : ∀ o x, idle a (T₁ o x))
    (ht : ∀ o x v, ‖T₁ o x v‖ ≤ b*‖v‖) : Screen.Limited (joint a T₁) (b+b) :=
  (Mirror.limited ha (hi true) (ht true)).plus (Mirror.limited ha (hi false) (ht false))

theorem gate (hu : Screen.Limited T b) (hz : Plateau.Window r s ξ Z) :
    Screen.Limited (Sieve.mask (Plateau.gate Z (disk L s) (disk L (s+16*r))) T) (2*b) := by
  constructor
  · intro x f φ
    simp only [Sieve.mask,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,hu.1 _ _ _]
  intro x φ
  have hp := (norm_nonneg _).trans (hu.2 x φ)
  rw [Sieve.mask,LinearMap.sum_apply,mul_assoc]
  refine (norm_sum_le ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (Plateau.sum_norm hz x) hp))
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [LinearMap.smul_apply,norm_smul]
  exact mul_le_mul_of_nonneg_left (hu.2 y _) (norm_nonneg _)

end Thicket
end Moat
