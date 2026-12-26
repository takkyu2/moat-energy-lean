module

public import Moat.WillowWitness

/-! # Comparison with the target coefficient after the finite-volume estimates
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Willow
open Moat.Chords Moat.Cloud Moat.Pane Moat.Across Moat.Spectral
open Moat.Dual Moat.Aperture Moat.Record Moat.Side
variable {L N j n : ℕ} [NeZero L] {k q i l : Site L}
    {Z Y W : Finset (Site L)} {r d t h τ δ a b w u v A B C θ α s ξ : ℝ}
    {f g m : Site L → ℝ} {F : Site L → Site L → ℝ}
    {ψ : Wave (Site L)} {T U : Tag L} {o : Bool}
local notation "𝑉" => volume L
local notation "𝑋" => innerCut L d h
local notation "𝑌" => Axial.cap (L:=L) d h true
local notation "𝑬" => edges L (16*δ^2) h


open Moat.Mirror Moat.Thicket
variable {I : Type} [Fintype I] [Nonempty I]
    {T₀ T₁ T₂ : Bool → Mirror.Test I L} {σ : Site L → ℝ}
    {K ρ β μ ε ξ₀ B₀ x z H : ℝ}

variable {W₀ : Finset (Site L)} {i₁ i₂ i₃ : I}
local notation "𝒵" => pieces L r
local notation "𝒴" => disk L s
local notation "𝒲" => disk L (s+16*r)
local notation "𝜎" => Plateau.gate 𝒵 𝒴 𝒲
local notation "𝒇" => Axial.core (L:=L) d u
local notation "𝒈" => Twin.outer (L:=L) d u v
local notation "𝑼" => Thicket.list 𝒵 𝒴 𝒲 d α r w n

def output (d ξ c ε a : ℝ) :=
  Receiver.rate d ξ c (1+ξ) (Tariff.price ξ ξ)*((2+16*ε)/4) + 2*a

def input (ε a : ℝ) := 1/2-30*ε-6*a

structure Fit (D d ξ c ε a : ℝ) : Prop where
  pos : 0 < input ε a
  room : D*output d ξ c ε a < input ε a ^ 2

theorem compare {c D γ y e₀ e₁ : ℝ}
    (hx : 0 < x) (hz : 0 < z) (hε : 0 < ε) (ha : 0 < a) (hξ : 0 < ξ) (hc : 1 < c)
    (hf : Fit D d ξ c ε a) (hn : (N:ℝ) ≤ (1+ε)*x^4*𝑉)
    (h₀ : e₀ ≤ a*x^4*𝑉) (h₁ : e₁ ≤ a*x^4*𝑉)
    (hy : x^4*𝑉/2 ≤ |y|+30*ε*(x^4*𝑉)+e₀+e₁)
    (hb : Ascent.width x z*(max (|y|-4*a*x^4*𝑉) 0)^2 ≤
      (Receiver.rate d ξ c (1+ξ) (Tariff.price ξ ξ)*(((1+15*ε)*x^4*𝑉+N)/(4*x^4)) +
          2*a*𝑉)*Truncated.band (γ^2) ψ) :
    D*(x^10/z^2)*𝑉 ≤ Truncated.band (γ^2) ψ := by
  have hv := volume_pos L
  have ht := Tariff.price_pos hξ hξ.le
  have hr : 0 ≤ Receiver.rate d ξ c (1+ξ) (Tariff.price ξ ξ) := by
    have := zero_lt_one.trans hc
    unfold Receiver.rate
    positivity
  have hu : 0 < output d ξ c ε a := by unfold output;positivity
  have hh : 0 ≤ Truncated.band (γ^2) ψ := sum_nonneg fun _ _ => by positivity
  have hp := hf.pos
  apply le_of_mul_le_mul_left _ (mul_pos hu hv)
  calc
    _ = D*output d ξ c ε a * (x^10/z^2*𝑉^2) := by ring
    _ ≤ input ε a ^ 2 * (x^10/z^2*𝑉^2) :=
      mul_le_mul_of_nonneg_right hf.room.le (by positivity)
    _ = Ascent.width x z * (input ε a*x^4*𝑉)^2 := by rw [Ascent.width];ring
    _ ≤ Ascent.width x z*(max (|y|-4*a*x^4*𝑉) 0)^2 := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (le_max_of_le_left ?_) _) (by unfold Ascent.width;positivity)
      rw [input]
      linarith only [hy,h₀,h₁]
    _ ≤ _ := hb.trans (mul_le_mul_of_nonneg_right (by
      rw [output,add_mul _ (2*a),mul_assoc (Receiver.rate ..)]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hr) le_rfl
      rw [div_le_iff₀ (by positivity)]
      linarith only [hn]) hh)

end Willow
end Moat
