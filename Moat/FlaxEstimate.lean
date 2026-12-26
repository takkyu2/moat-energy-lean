module

public import Moat.FlaxMass

/-! # Exact conversion of the Fourier synthesis error to the trimer price
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Flax
open Moat.Chords Moat.Shear Moat.Spectral Moat.Loam Moat.Wren
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v P ζ k l : Site L} {o : Bool} {p w n e r t a b ε θ H : ℝ}
    {U : Site L → Site L → E}
local notation "𝑉" => volume L
local notation "𝑶" => Loam.cut p w
local notation "𝑯" => (w/n*𝑉)

open Moat.Axial Moat.Mirror Moat.Flux
variable {I : Type} [Fintype I] {d : ℝ}
    {M : Site L → Site L → Bool × Label L → ℝ}
    {V : Site L → Bool × Label L → Op I (Site L)} {ψ : Wave (Site L)}
    {Y : Bool → Site L → Wave (Space I (Site L))}
local notation "𝑼" => source M (incoming d V ψ)
local notation "𝑴" => (∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)
local notation "𝑹" => model p w n Y

theorem estimate (hn : 0 < n) (hw : 0 < w) (hp : 0 < p) (hp' : p ≤ 1)
    (hl : 1 ≤ w*L) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hm : |𝑴-n*𝑉| ≤ ε*(n*𝑉))
    (h : ∀ v, Fiber.Far (1/(1/p^6)) (1/p^6) w v →
      Lagoon.bill d n M V ψ (target w) Y v ≤ ε*(n*𝑉)) :
    Lime.bill (Lime.mask 𝑶) 𝑹 ≤ 4/p*𝑯 ∧
    Lime.bill (Lime.mask 𝑶) (𝑼-𝑹) ≤ ε/p*𝑯 := by
  have hh := volume_pos L
  refine ⟨mass hn hw hp hp' hl ?_,integrated hn hw hp hp' hl he ?_⟩
  · linarith only [(abs_le.mp hm).2,mul_le_of_le_one_left (by positivity : 0 ≤ n*𝑉) he']
  intro v hv
  have h₀ := h v (Loam.far hp hp' hw hv)
  simp only [slice,Pi.sub_apply,smul_sub,scaled hn hv]
  exact h₀

end Flax
end Moat
