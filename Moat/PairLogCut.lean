module

public import Moat.PairLogExchange

/-! # Restoring the physical three-leg denominator at a radial cutoff
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace PairLog

open Moat.Atlas Moat.Chords Moat.Shear
variable {L : ℕ} [NeZero L] {k l q P : Site L}
  {r t w u a b e δ s₀ T B D A d α η : ℝ}
local notation "𝑉" => volume L


variable {v m n : Site L} {σ b₀ : ℝ}

def radius (σ : ℝ) (v : Site L) := max σ (height v)
def sumSq (k l v : Site L) := height k^2+height l^2+height v^2

/-- Agrees with the physical inverse at every point where at least one leg
has radial height at least σ. The cap is symmetric in all three legs. -/
def propagator (σ : ℝ) (k l v : Site L) := (max (σ^2) (sumSq k l v))⁻¹

omit [NeZero L] in
theorem radius_pos (hσ : 0 < σ) (v : Site L) : 0 < radius σ v :=
  hσ.trans_le (le_max_left ..)

omit [NeZero L] in
theorem physical (h : σ^2 ≤ sumSq k l v) :
    propagator σ k l v = (sumSq k l v)⁻¹ := by rw [propagator,max_eq_right h]

omit [NeZero L] in
theorem lower (σ : ℝ) (k l v : Site L) :
    (radius σ v)^2 ≤ max (σ^2) (sumSq k l v) ∧
    height k^2 ≤ max (σ^2) (sumSq k l v) ∧
    (radius σ v)^2+height k^2+height l^2 ≤ max (σ^2) (sumSq k l v)+(radius σ v)^2 := by
  unfold sumSq
  have h := le_max_right (σ^2) (height k^2+height l^2+height v^2)
  refine ⟨?_,by linarith only [h,sq_nonneg (height l),sq_nonneg (height v)],
    by linarith only [h,sq_nonneg (height v)]⟩
  rcases le_total σ (height v) with ha|ha
  · rw [radius,max_eq_right ha]
    linarith only [h,sq_nonneg (height k),sq_nonneg (height l)]
  rw [radius,max_eq_left ha]
  exact le_max_left ..

omit [NeZero L] in
theorem charge (hσ : 0 < σ) (P v q : Site L) :
    propagator σ q (P-q) v ≤
      Trio.inverse (radius σ v) P q +
        4*(Track.weight (radius σ v) q * Trio.inverse (radius σ v) P q) := by
  let M := max (σ^2) (sumSq q (P-q) v)
  let d := radius σ v
  let z := d^2+height q^2+height (P-q)^2
  have hd : 0 < d := radius_pos hσ v
  obtain ⟨h₁,h₂,h₃⟩ := lower σ q (P-q) v
  have hp : 0 < M := (sq_pos_of_pos hd).trans_le h₁
  have hz : 0 < z := by unfold z;positivity
  have hq := height_nonneg q
  have h : (d+height q)^2 ≤ 4*M := by
    linarith only [h₁,h₂,sq_nonneg (d-height q)]
  change M⁻¹ ≤ z⁻¹ + 4*((d/(d+height q))^2*z⁻¹)
  have he : d^2 ≤ 4*(d/(d+height q))^2*M := by
    rw [div_pow,←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg d)]
  rw [←mul_assoc,←one_add_mul,←one_div,←div_eq_mul_inv,div_le_div_iff₀ hp hz,one_mul]
  change z ≤ M+d^2 at h₃
  linarith only [h₃,he]

end PairLog
end Moat
