module

public import Moat.GinkgoTurns

/-! # Blowup factor only where a remaining leg is small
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
variable {T : ℝ}

def fringe (T : ℝ) (l v : 𝑲) : ℝ :=
  if height l ≤ T ∨ height v ≤ T then 9 else 1

omit [NeZero L] in
theorem count_le (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) (hg : ∀ k, 0 ≤ g k ∧ g k ≤ 1)
    (hT : ∀ k, T < height k → f k = 0 ∧ g k = 0) (hk : f k = 1)
    (hu : g u = 1) (hu' : f u = 0) (l v : 𝑲) :
    count f k u l v * rest g k u l v ≤ fringe T l v := by
  rw [count,rest,hk,hu,hu',fringe]
  split
  · have h₁ := hf l
    have h₂ := hf v
    have h₃ := hg l
    have h₄ := hg v
    exact (mul_le_mul (show 1+0+f l+f v ≤ 3 by linarith)
      (show 1+g l+g v ≤ 3 by linarith) (by linarith) (by norm_num)).trans_eq (by norm_num)
  next hh =>
    have hl := hT l (lt_of_not_ge fun h => hh (.inl h))
    have hv := hT v (lt_of_not_ge fun h => hh (.inr h))
    simp [hl.1,hl.2,hv.1,hv.2]

omit [InnerProductSpace ℂ E] in
theorem separate (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) (hg : ∀ k, 0 ≤ g k ∧ g k ≤ 1)
    (hT : ∀ k, T < height k → f k = 0 ∧ g k = 0)
    (h : ∀ k u l v, B k u l v ≠ 0 → f k = 1 ∧ g u = 1 ∧ f u = 0)
    (hF : ∀ k u l v, 0 ≤ F k u l v) (h₁ : ∀ k u l v, F u l v k = F k u l v)
    (h₂ : ∀ k u l v, F k l v u = F k u l v) :
    total (fun k u l v => F k u l v*mass (orbit B) k u l v) ≤
      12*total (fun k u l v => F k u l v*fringe T l v*mass B k u l v) := by
  refine (placements (B:=B) (f:=f) (g:=g) (fun k => (hf k).1) (fun k => (hg k).1)
    (fun k u l v hb => ⟨(h k u l v hb).1,(h k u l v hb).2.1⟩) hF h₁ h₂).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine sum_le_sum fun k _ => sum_le_sum fun u _ => sum_le_sum fun l _ =>
    sum_le_sum fun v _ => ?_
  dsimp only [mass]
  by_cases hb : B k u l v = 0
  · simp [hb]
  obtain ⟨hk,hu,hu'⟩ := h k u l v hb
  rw [mul_assoc (F k u l v) (count f k u l v) (rest g k u l v)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (count_le hf hg hT hk hu hu' l v) (hF ..)) (sq_nonneg _)

end Ginkgo
end Moat
