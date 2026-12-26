module

public import Moat.TrackCharge
public import Moat.OrbitBins

/-! # From rectangles to fractional windows with the full first-leg charge
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fringe
open Moat.Chords Moat.Mirror Moat.Spectral
variable {L N : ℕ} [NeZero L] {k q p : Site L} {Z S R : Finset (Site L)}
    {x z α t u a b r d A M C : ℝ} {ψ : Wave (Site L)} {f g : Site L → ℝ}


theorem linear {X : Type*} [Fintype X] {f : X → ℝ}
    (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) (v : X → ℝ) :
    ∃ S : Finset X, (∀ k ∈ S, f k ≠ 0) ∧ ∑ k, f k * v k ≤ ∑ k ∈ S, v k := by
  refine ⟨univ.filter (fun k => f k ≠ 0 ∧ 0 ≤ v k),fun k hk => (mem_filter.mp hk).2.1,?_⟩
  rw [sum_filter]
  apply sum_le_sum
  intro k _
  split
  · rename_i h
    exact mul_le_of_le_one_left h.2 (hf k).2
  rename_i h
  by_cases he : f k = 0
  · simp [he]
  exact mul_nonpos_of_nonneg_of_nonpos (hf k).1 (le_of_not_ge fun hv => h ⟨he,hv⟩)

theorem weighted {X : Type*} [Fintype X] {f : X → ℝ}
    (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) (v m : X → ℝ) (B : ℝ)
    (h : ∀ S : Finset X, (∀ k ∈ S, f k ≠ 0) → (∑ k ∈ S, v k)^2 ≤ B + ∑ k ∈ S, m k) :
    (∑ k, f k * v k)^2 ≤ B + ∑ k, f k * m k := by
  let y := ∑ k, f k * v k
  obtain ⟨S,hS,hv⟩ := linear hf (fun k => 2*y*v k - m k)
  simp only [mul_sub,mul_left_comm (f _) (2*y),sum_sub_distrib,←mul_sum] at hv
  change 2*y*y - _ ≤ _ at hv
  change y^2 ≤ _
  linarith only [hv,h S hS,sq_nonneg (y-∑ k ∈ S, v k)]

def fee (ψ : Wave (Site L)) (f : Site L → ℝ) := ∑ k, f k * ‖mode k ψ‖^2

theorem fractional {K : Square L} (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1)
    (hg : ∀ k, 0 ≤ g k ∧ g k ≤ 1)
    (h : ∀ S R, (∀ k ∈ S, f k ≠ 0) → (∀ q ∈ R, g q ≠ 0) →
      rect K S R ^ 2 ≤ occ ψ S * C) :
    bill K (rank f g)^2 ≤ fee ψ f * C := by
  have he : bill K (rank f g) = ∑ k, f k * ∑ q, g q * K k q := by
    simp only [bill,rank,mul_assoc,mul_sum]
  rw [he]
  refine le_trans (weighted hf _ (fun k => ‖mode k ψ‖^2 * C) 0 ?_) (by
    simp only [zero_add,fee,sum_mul,mul_assoc,le_refl])
  intro S hS
  rw [sum_comm]
  simp only [←mul_sum,zero_add,←sum_mul]
  have h' (R : Finset (Site L)) (hR : ∀ q ∈ R, g q ≠ 0) :
      (∑ q ∈ R, ∑ k ∈ S, K k q)^2 ≤ occ ψ S * C + ∑ _q ∈ R, (0:ℝ) := by
    rw [sum_comm,sum_const_zero,add_zero]
    exact h S R hS hR
  simpa only [mul_zero,sum_const_zero,add_zero,occ] using
    weighted hg _ (fun _ => 0) _ h'

end Fringe
end Moat
