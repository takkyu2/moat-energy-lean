module

public import Moat.DuneIntegral
public import Moat.TulipResult
public import Moat.BalsaResult

/-! # Finite part of the uncorrected triple price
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

def base (x p ε r : ℝ) :=
  2*B₁ + Cove.factor x p ε*(2*Transfer.charge 0 0 + Dune.defect x) +
    (8/p*(r/(π*p^6)) + (8*(x^6*π) + Cress.deficit p LZ.first))

def signed (M ε : ℝ) := (M + |M| * ε)/8

def rate (τ p : ℝ) := 4*τ*Mica.extra + (3+2/τ+4*τ)*Loam.leak p

def fee (τ p d ε : ℝ) :=
  let D := Flax.ceiling p (Balsa.bound p)
  d*D*(4/p) + (3+1/d+2/τ+4*τ)*D*(ε/p)

def side (τ p d ε x r : ℝ) :=
  signed (base x p ε r) ε + fee τ p d ε

theorem weighted_mass {M V m : ℝ} (hw : 0 < w) (hn : 0 < n)
    (hm : |m-n*V| ≤ ε*(n*V)) :
    w/(8*n^2)*(M*m) ≤ signed M ε * (w/n*V) := by
  have hh := (le_abs_self (M*(m-n*V))).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hm (abs_nonneg _) :
    |M*(m-n*V)| ≤ |M| * (ε*(n*V)))
  have hb : M*m ≤ (M+|M| * ε)*(n*V) := by linarith only [hh]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ w/(8*n^2))).trans_eq
    (by rw [signed];field_simp)

theorem part_le (hL : 4 ∣ L) (h : Scale x L (p^6) (1/p) 𝒘)
    (hp : 0 < p) (hp' : p ≤ 1) (he : 0 ≤ ε) (he' : ε ≤ p^6)
    (ht : z.θ/64 ≤ x^360) (hs : Active (z.θ/64) (ε*𝒘) Y) :
    𝑺 𝓧 ≤ Cove.factor x p ε*(2*Transfer.charge 0 0 + Dune.defect x)*𝑴 := by
  apply Tulip.score_le
  intro o ζ hζ
  have hh := hs o ζ hζ
  exact (Cove.result hL h hp hp' he he' (hh.2.trans ht) hh.1 𝜎).trans
    (mul_le_mul_of_nonneg_left (Dune.result hL h) (sq_nonneg _))

end Lupin
end Moat
