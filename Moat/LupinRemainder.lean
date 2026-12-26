module

public import Moat.LupinPrice

/-! # Control of the signed diagonal together with the positive exchange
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

theorem expand (hw : 0 < 𝒘) (he : ε ≤ 1) (hs : Active θ (ε*𝒘) Y) :
    Active θ 𝒘 Y := fun o ζ hζ =>
  ⟨(hs o ζ hζ).1.trans (mul_le_of_le_one_left hw.le he),(hs o ζ hζ).2⟩

theorem remainder_le (s : Quill.Mesh L z) (hp : 0 < p) (hp' : p ≤ 1) (hα : 8*z.α ≤ p^6)
    (hσ : 𝜎 ≤ p^6*𝒘) (hB : z.B*𝒘 ≤ z.totalWidth) (hb : 1/p ≤ z.B)
    (h : Scale x L (p^6) (1/p) 𝒘) (ht : z.θ/64 ≤ x^360)
    (hL : 4 ∣ L) (hn : 0 < n) (he : 0 ≤ ε) (he' : ε ≤ p^6)
    (hm : |𝑴-n*𝑉| ≤ ε*(n*𝑉)) (hs : Active (z.θ/64) (ε*𝒘) Y) :
    Loam.remainder z 𝑼 ≤ signed (base x p ε 𝒓) ε * (𝒘/n*𝑉) := by
  have hw := s.width
  have hh := le_of_abs_le (Tulip.result s hp hp' hα hσ hB hb h ht hn
    (expand hw (he'.trans (pow_le_one₀ hp.le hp')) hs))
  refine le_trans ?_ (weighted_mass hw hn hm)
  have hu := mul_le_mul_of_nonneg_left (part_le hL h hp hp' he he' ht hs)
    (by positivity : 0 ≤ 𝒘/(8*n^2))
  unfold base
  unfold Cress.drift at hh
  linarith only [hh,hu]

end Lupin
end Moat
