module

public import Moat.GinkgoMultiplicity

/-! # Charge the number of possible first legs before summing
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
omit [InnerProductSpace ℂ E] in
theorem turn_bill (hf : ∀ k, 0 ≤ f k) (h : ∀ k u l v, B k u l v ≠ 0 → f k = 1)
    (hF : ∀ k u l v, 0 ≤ F k u l v) (h₁ : ∀ k u l v, F u l v k = F k u l v) :
    total (fun k u l v => F k u l v*mass (turns B) k u l v) ≤
      4*total (fun k u l v => F k u l v*count f k u l v*mass B k u l v) := by
  rw [←turn_sum]
  refine sum_le_sum fun k _ => sum_le_sum fun u _ => sum_le_sum fun l _ =>
    sum_le_sum fun v _ => ?_
  have hc (k u l v : 𝑲) : count f u l v k = count f k u l v := by unfold count;ring
  refine (mul_le_mul_of_nonneg_left (turn_count hf h k u l v) (hF k u l v)).trans_eq ?_
  simp only [turns,h₁ l v k u,h₁ u l v k,h₁ k u l v,hc l v k u,hc u l v k,hc k u l v,
    mul_add,mul_assoc]

omit [InnerProductSpace ℂ E] in
theorem in_bill (hf : ∀ k, 0 ≤ f k) (h : ∀ k u l v, B k u l v ≠ 0 → f u = 1)
    (hF : ∀ k u l v, 0 ≤ F k u l v) (h₁ : ∀ k u l v, F k l v u = F k u l v) :
    total (fun k u l v => F k u l v*mass (inside B) k u l v) ≤
      3*total (fun k u l v => F k u l v*rest f k u l v*mass B k u l v) := by
  rw [←in_sum]
  refine sum_le_sum fun k _ => sum_le_sum fun u _ => sum_le_sum fun l _ =>
    sum_le_sum fun v _ => ?_
  have hc (k u l v : 𝑲) : rest f k l v u = rest f k u l v := by unfold rest;ring
  refine (mul_le_mul_of_nonneg_left (in_count hf h k u l v) (hF k u l v)).trans_eq ?_
  simp only [inside,h₁ k l v u,h₁ k u l v,hc k l v u,hc k u l v,mul_add,mul_assoc]

omit [InnerProductSpace ℂ E] in
theorem placements (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (h : ∀ k u l v, B k u l v ≠ 0 → f k = 1 ∧ g u = 1)
    (hF : ∀ k u l v, 0 ≤ F k u l v) (h₁ : ∀ k u l v, F u l v k = F k u l v)
    (h₂ : ∀ k u l v, F k l v u = F k u l v) :
    total (fun k u l v => F k u l v*mass (orbit B) k u l v) ≤
      12*total (fun k u l v => F k u l v*count f k u l v*rest g k u l v*mass B k u l v) := by
  have ho (k u l v : 𝑲) (hb : inside B k u l v ≠ 0) : f k = 1 := by
    by_contra hh
    have hz (u l v) : B k u l v = 0 := by_contra fun h₀ => hh (h _ _ _ _ h₀).1
    exact hb (by simp [inside,hz])
  have hc (k u l v : 𝑲) : 0 ≤ F k u l v * count f k u l v :=
    mul_nonneg (hF ..) (add_nonneg (add_nonneg (add_nonneg (hf _) (hf _)) (hf _)) (hf _))
  have hu (k u l v : 𝑲) :
      F k l v u * count f k l v u = F k u l v * count f k u l v := by
    rw [h₂];unfold count;ring
  refine (turn_bill hf ho hF h₁).trans ?_
  rw [show (12:ℝ) = 4*3 by norm_num,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (in_bill hg (B:=B) (fun _ _ _ _ hw => (h _ _ _ _ hw).2) hc hu) (by norm_num)

end Ginkgo
end Moat
