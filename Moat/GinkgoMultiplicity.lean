module

public import Moat.GinkgoOrbit

/-! # Recover the exact multiplicity when the ordered pair is unique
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

omit [InnerProductSpace ℂ E] in
theorem weighted {s t A D : ℝ} {f g : E} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hf : ‖f‖^2 ≤ s*A) (hg : ‖g‖^2 ≤ t*D) :
    ‖f+g‖^2 ≤ (s+t)*(A+D) := by
  have h₀ := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le f g) 2
  have h₁ := mul_le_mul hf hg (sq_nonneg _) (by positivity)
  have h₂ : 2*‖f‖*‖g‖ ≤ s*D+t*A := by
    by_contra! h₃
    have h₄ := pow_lt_pow_left₀ h₃ (by positivity) (by decide : 2 ≠ 0)
    linarith only [h₄,h₁,sq_nonneg (s*D-t*A)]
  linarith only [h₀,h₁,h₂,hf,hg]

def count (f : 𝑲 → ℝ) (k u l v : 𝑲) := f k + f u + f l + f v
def rest (f : 𝑲 → ℝ) (_ u l v : 𝑲) := f u + f l + f v

def mass (B : 𝑲 → 𝑲 → 𝑲 → 𝑲 → E) (k u l v : 𝑲) := ‖B k u l v‖^2

variable {f : Site L → ℝ}

omit [NeZero L] [InnerProductSpace ℂ E] in
theorem active {x : E} (h : x ≠ 0 → f k = 1) :
    ‖x‖^2 ≤ f k * ‖x‖^2 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [h hx,one_mul]

omit [NeZero L] [InnerProductSpace ℂ E] in
theorem turn_count (hf : ∀ k, 0 ≤ f k) (h : ∀ k u l v, B k u l v ≠ 0 → f k = 1)
    (k u l v : 𝑲) :
    ‖turns B k u l v‖^2 ≤ count f k u l v * turns (mass B) k u l v := by
  have hi (a b c d : 𝑲) := active (h a b c d)
  exact weighted (add_nonneg (add_nonneg (hf k) (hf u)) (hf l)) (hf v)
    (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
    (weighted (add_nonneg (hf k) (hf u)) (hf l)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
      (weighted (hf k) (hf u) (sq_nonneg _) (sq_nonneg _) (hi k u l v) (hi u l v k))
      (hi l v k u)) (hi v k u l)

omit [NeZero L] [InnerProductSpace ℂ E] in
theorem in_count (hf : ∀ k, 0 ≤ f k) (h : ∀ k u l v, B k u l v ≠ 0 → f u = 1)
    (k u l v : 𝑲) :
    ‖inside B k u l v‖^2 ≤ rest f k u l v * inside (mass B) k u l v := by
  have hi (a b c d : 𝑲) := active (h a b c d)
  exact weighted (add_nonneg (hf u) (hf l)) (hf v)
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    (weighted (hf u) (hf l) (sq_nonneg _) (sq_nonneg _) (hi k u l v) (hi k l v u))
    (hi k v u l)

end Ginkgo
end Moat
