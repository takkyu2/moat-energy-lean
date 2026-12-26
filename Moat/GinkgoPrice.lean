module

public import Moat.GinkgoSeparate
public import Moat.GinkgoWeight

/-! # Sharp factor two in the four-leg cost
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Ginkgo
open Moat.Mirror Moat.Spectral Moat.Skein Moat.Aegis
variable {L : ℕ} [NeZero L] {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {k u l p v P : Site L} {r a σ : ℝ} {S : Finset (Site L)} {ψ : Wave (Site L)}
local notation "𝑿" => Wave (Space I (Site L))
local notation "𝑽" => volume L
local notation "𝑲" => Site L

open Moat.Chords
variable {B G : Site L → Site L → Site L → Site L → E}
    {F : Site L → Site L → Site L → Site L → ℝ}
set_option maxHeartbeats 800000

variable {f g : Site L → ℝ}
variable {T : ℝ} {m : Site L → Site L → ℝ}
    {U : Site L → Site L → Site L → E}

def charge (a σ T : ℝ) (B : 𝑲 → 𝑲 → 𝑲 → 𝑲 → E) :=
  total (fun k u l v => (prop σ k u l v + a)*fringe T l v*mass B k u l v)

theorem price (ha : 0 ≤ a) (hσ : 0 < σ)
    (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) (hg : ∀ k, 0 ≤ g k ∧ g k ≤ 1)
    (hT : ∀ k, T < height k → f k = 0 ∧ g k = 0)
    (h : ∀ k u l v, B k u l v ≠ 0 → f k = 1 ∧ g u = 1 ∧ f u = 0) :
    𝑽^3*weightedSum a σ B ≤ 2*charge a σ T B := by
  have hx := separate (F:=fun k u l v => prop σ k u l v + a) hf hg hT h
    (fun k u l v => add_nonneg (prop_pos hσ k u l v).le ha)
    (fun k u l v => by rw [prop_cycle])
    (fun k u l v => by unfold prop; rw [show square k l v u = square k u l v by unfold square;ring])
  unfold charge
  linarith only [(pay hσ ha B).trans hx]

end Ginkgo
end Moat
