module

public import Moat.GinkgoOrbit

/-! # The four-leg resolvent and its exact kinetic partition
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

def square (k u l v : 𝑲) := height k^2+height u^2+height l^2+height v^2

def prop (σ : ℝ) (k u l v : 𝑲) := (max (σ^2) (square k u l v))⁻¹

def coeff (σ : ℝ) (B : 𝑲 → 𝑲 → 𝑲 → 𝑲 → E) (k u l v : 𝑲) :=
  ((g (momentum k)/(3*(L:ℝ)*𝑽)*prop σ k u l v:ℝ):ℂ) • orbit B k u l v

omit [NeZero L] in
theorem square_cycle (k u l v : 𝑲) : square u l v k = square k u l v := by
  unfold square;ring

omit [NeZero L] in
theorem prop_cycle (σ : ℝ) (k u l v : 𝑲) : prop σ u l v k = prop σ k u l v := by
  unfold prop; rw [square_cycle]

omit [NeZero L] in
theorem prop_pos (hσ : 0 < σ) (k u l v : 𝑲) : 0 < prop σ k u l v :=
  inv_pos.mpr ((sq_pos_of_pos hσ).trans_le (le_max_left ..))

theorem distribute (hF : ∀ k u l v, F u l v k = F k u l v) :
    total (fun k u l v => square k u l v * F k u l v) =
      4*total (fun k u l v => height k^2 * F k u l v) := by
  rw [←turn_sum]
  refine congrArg total (funext fun k => funext fun u => funext fun l => funext fun v => ?_)
  simp only [turns,square,hF l v k u,hF u l v k,hF k u l v,add_mul]

omit [NeZero L] [InnerProductSpace ℂ E] in
theorem orbit_zero {Q : 𝑲 → 𝑲 → 𝑲 → 𝑲 → Prop}
    (hQ : ∀ k u l v, Q k u l v → B k u l v = 0)
    (h₁ : ∀ k u l v, Q k u l v → Q u l v k)
    (h₂ : ∀ k u l v, Q k u l v → Q k l v u)
    (h : Q k u l v) : orbit B k u l v = 0 := by
  have hi (a b c d) (he : Q a b c d) : inside B a b c d = 0 := by
    simp only [inside,hQ _ _ _ _ he,hQ _ _ _ _ (h₂ _ _ _ _ he),
      hQ _ _ _ _ (h₂ _ _ _ _ (h₂ _ _ _ _ he)),add_zero]
  simp only [orbit,turns,hi _ _ _ _ h,hi _ _ _ _ (h₁ _ _ _ _ h),
    hi _ _ _ _ (h₁ _ _ _ _ (h₁ _ _ _ _ h)),
    hi _ _ _ _ (h₁ _ _ _ _ (h₁ _ _ _ _ (h₁ _ _ _ _ h))),add_zero]

omit [NeZero L] [InnerProductSpace ℂ E] in
theorem narrow (hB : ∀ k u l v, B k u l v ≠ 0 → σ^2 ≤ square k u l v)
    (h : ¬σ^2 ≤ square k u l v) : orbit B k u l v = 0 := by
  exact orbit_zero (Q:=fun k u l v => ¬σ^2 ≤ square k u l v)
    (fun _ _ _ _ hn => by_contra fun h => hn (hB _ _ _ _ h))
    (fun a b c d hn => by rw [square_cycle];exact hn)
    (fun a b c d hn => by rw [show square a c d b = square a b c d by unfold square;ring];exact hn) h

end Ginkgo
end Moat
