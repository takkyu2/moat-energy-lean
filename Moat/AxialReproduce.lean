module

public import Moat.AxialFourier

/-! # Reproducing packet products in a common frequency set
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Axial
open Moat.Chords Moat.Cloud Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {Z Y W : Finset (Site L)} {s ε b : ℝ} {n : ℕ}
open Moat.Pane
variable {x y z i j : Site L} {f g : Site L → ℝ} {X P H : ℝ}
open Moat.EdgeMask Moat.Shear
variable {o : Bool} {θ R u : ℝ}

theorem pair_plane {k l : Site L} (h : k+l ∈ Y) (a b : ℂ) (x y z : Site L) :
    ∑ u, Moat.kernel Y x u *
      (a*plane k u * conj (plane k y) * (b*plane l u * conj (plane l z))) =
        a*plane k x * conj (plane k y) * (b*plane l x * conj (plane l z)) := by
  have he (u : Site L) : a*plane k u * conj (plane k y) * (b*plane l u * conj (plane l z)) =
      (a*b)*(Localized.outer k u y * Localized.outer l u z) := by
    unfold Localized.outer
    ring
  simp_rw [he,mul_left_comm (Moat.kernel Y x _) (a*b),←mul_sum,pair_kernel h]

theorem reproduce {Y : Finset (Site L)} {f g : Site L → ℝ}
    (hc : ∀ k l, f k ≠ 0 → g l ≠ 0 → k+l ∈ Y) (x y z : Site L) :
    ∑ u, Moat.kernel Y x u * (packet f u y * packet g u z) = packet f x y * packet g x z := by
  have he (u : Site L) : packet f u y * packet g u z =
      ∑ k, ∑ l, ((f k:ℂ)*plane k u * conj (plane k y)) *
        ((g l:ℂ)*plane l u * conj (plane l z)) := by
    rw [packet,packet,sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum ..
  simp_rw [he,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  by_cases hk : f k = 0
  · simp [hk]
  by_cases hl : g l = 0
  · simp [hl]
  exact pair_plane (hc _ _ hk hl) _ _ _ _ _

theorem reproduce_sq {Y : Finset (Site L)} {f g : Site L → ℝ}
    (hc : ∀ k l, f k ≠ 0 → g l ≠ 0 → k+l ∈ Y) (x y z : Site L) :
    ‖packet f x y‖^2 * ‖packet g x z‖^2 ≤
      frac Y * ∑ u, ‖packet f u y‖^2 * ‖packet g u z‖^2 := by
  rw [←mul_pow,←norm_mul,←reproduce hc]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  simp only [norm_mul]
  refine (sum_mul_sq_le_sq_mul_sq ..).trans_eq ?_
  simp_rw [mul_pow]
  exact congrArg (· * ∑ u, ‖packet f u y‖^2 * ‖packet g u z‖^2) (kernel_weight Y x)

end Axial
end Moat
