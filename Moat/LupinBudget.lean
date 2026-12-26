module

public import Moat.LupinPrice

/-! # The exchange tolerance separates into two linear budgets
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Lupin
open Moat.Chords Moat.Shear Moat.Spectral Moat.Loam Moat.Wren Moat.Flax
open Moat.Cress Moat.Ribbon
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v P ζ k l : Site L} {o : Bool} {p w n e r t a b ε θ H α B σ : ℝ}
    {U : Site L → Site L → E} {Y : Bool → Site L → E} {z : Quill.Size}
local notation "𝑉" => volume L
local notation "𝑶" => Loam.cut p w
local notation "𝑾" => Cress.weight p w
local notation "𝑴" => (∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)
local notation "𝑹" => Flax.model p w n Y

open Moat.LZ Tulip
variable {x y : ℝ} {f g : Bool → Site L → ℝ}
local notation "𝒘" => z.w
local notation "𝜎" => z.σ
local notation "𝑺" => score Y
local notation "𝑼" => Flax.model p z.w n Y
local notation "𝓔" => (8/p*Cress.drift p z + (8*(x^6*π) + Cress.deficit p LZ.first))
local notation "𝓧" => Tulip.cross z.σ p z.w

variable {τ d : ℝ}
local notation "𝒟" => Flax.ceiling p (Balsa.bound p)
local notation "𝒓" => (z.e*log (1/z.w))

variable {J : Type} [Fintype J] {A η : ℝ}

omit [InnerProductSpace ℂ E] in
theorem linear (z : Quill.Size) (A b : ℝ) (T : Skein.Input L (Bool × J) E) :
    Loam.budget z A b T = b*Loam.budget z A 1 T := by
  unfold Loam.budget Lime.pool Loam.cost
  ring

omit [InnerProductSpace ℂ E] in
theorem penalty (τ p d ε H : ℝ) (z : Quill.Size) (A : ℝ)
    (T : Skein.Input L (Bool × J) E) :
    Lime.penalty τ d (Flax.ceiling p (Balsa.bound p))
      (Loam.budget z A Mica.extra T) (Loam.budget z A (Loam.leak p) T) (4/p*H) (ε/p*H) =
      rate τ p * Loam.budget z A 1 T + fee τ p d ε * H := by
  rw [linear z A Mica.extra,linear z A (Loam.leak p)]
  unfold Lime.penalty rate fee
  ring

end Lupin
end Moat
