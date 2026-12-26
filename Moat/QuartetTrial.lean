module

public import Moat.QuartetBlock

/-! # Canonical trial bound in terms of two-, three- and four-leg arrays
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Quartet
open Moat.Graft Moat.Bath
variable {X : Type} [Fintype X] {V : Pair X} {T : Triple X}
    {B R : ℕ} [NeZero B] {x y : Site B} {t n a b d g h v : ℝ}


open Moat.Duet
variable {Q : Site B} {f : Site B → ℝ} {S : Kernel B} {A : Four (Site B)}
local notation "𝑻" => (three Q S)
local notation "𝑽" => (two f)
local notation "𝑭" => (seed 𝑽 𝑻 A)
local notation "𝒛" => (tone Q t)
variable {D G H : ℝ}

theorem trial (hr : 0 < R) (hB : 2*R ≤ B) (hq : Axis Q) (hf : ∀ p, f (-p) = f p) (hu : Full Q S) (ha : symmetric A)
    (hm : ∑ p, f p = t^2) (ht : 0 ≤ t)
    (ha₀ : ∀ x, level f S + cube (A x)/6 ≤ a^2) (ha' : 0 ≤ a)
    (hd : ∀ x, first (Duet.residual t f S) + square (A x x + (2*𝒛 x) • 𝑻 x)/2 +
      2*t^2*cube (A x)/3 ≤ D^2) (hd' : 0 ≤ D)
    (hg : ∀ x, expense Q f S + cube (stencil A x)/6 ≤ G^2) (hg' : 0 ≤ G)
    (hh : ∀ x, expense Q (push f) (lift Q S) + cube (stencil (stencil A) x)/6 ≤ H^2)
    (hh' : 0 ≤ H)
    (hn : 0 < n) (hn' : n < 1) (hs : 4*(overhead B a * a) ≤ t) :
    (∀ v : ℝ, 0 < v → n + loss R B t a D ≤ (t-4*(overhead B a * a))^2 →
      reduced .hard n ≤ Duet.cost R B a G + Mosaic.Ramp.bend R (overhead B a*a) (overhead B a*H)/v +
        (9+v)*loss R B t a D) ∧
    (∀ U : ℝ, ∀ hU : 0 < U, n ≤ (t-4*(overhead B a * a))^2 →
      reduced (.finite U hU) n ≤ Duet.cost R B a G + U/2*loss R B t a D) := by
  have hu₀ := vac 𝑽 𝑻 A
  have ht₀ := tone_norm hq ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := block_rates (cap 𝑽 𝑻 A) hu₀ ht₀
    (fun i => (level_eq hq hf hu ha i).le.trans (ha₀ i)) ha'
    (fun i => (defect_eq hq hf hu ha hm ht i).le.trans (hd i)) hd'
    (fun i => (price_eq hq hf hu ha i).le.trans (hg i)) hg'
    (fun i => (bend_eq hq hf hu ha i).le.trans (hh i)) hh'
  exact ⟨fun _ hv hmass => Mosaic.Ramp.trial_hard hr hB (block_unit hu₀) (tone_zero hq t)
      ht₀ h₁ h₂ h₃ h₄ hn hn' hs hmass hv,
    fun _ hU hmass => Mosaic.Ramp.trial_finite hU hr hB (block_unit hu₀) (tone_zero hq t)
      ht₀ h₁ h₂ h₃ hn hn' hs hmass⟩

end Quartet
end Moat
