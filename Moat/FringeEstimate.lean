module

public import Moat.FringeWindow

/-! # Absorbing the normal cost into the smaller radial width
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

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    {W : Site L → J → ℝ} {T : Site L → J → Op I (Site L)}
    {σ : Repulsion}

variable {B D β ε δ ρ : ℝ}


def estimate (ψ : Wave (Site L)) (a C : ℝ) (K : Square L) :=
  ∀ t u, a ≤ u → u ≤ t → ∀ f g,
    (∀ k, 0 ≤ f k ∧ f k ≤ (1:ℝ)) → (∀ q, 0 ≤ g q ∧ g q ≤ (1:ℝ)) →
    (∀ k, f k ≠ 0 → height k ≤ t) → (∀ q, g q ≠ 0 → height q ≤ u) →
    bill K (rank f g)^2 ≤ C * (t*u) * fee ψ f

def rate (α A M : ℝ) := 10^19 * factor α ^ 2 * A * M

theorem fee_nonneg (ψ : Wave (Site L)) (hf : ∀ k, 0 ≤ f k) :
    0 ≤ fee ψ f :=
  sum_nonneg fun k _ => mul_nonneg (hf k) (sq_nonneg _)

theorem absorb (hr : 1 < r) (hα : 0 < α) (hψ : State σ N ψ)
    (hi : ∀ y j, idle r (T y j)) (hM : 0 < M)
    (hT : ∀ y v, ∑ j, ‖T y j v‖^2 ≤ M*‖v‖^2)
    (hA : 0 ≤ A) (hW : ∀ p, ∑ j, W p j ^ 2 ≤ A)
    (ho : ∀ p, W p ≠ 0 → Origin α a p)
    (ha : 0 < a) (hL : 1 ≤ a * L)
    (hz : 0 < (Z.card:ℝ)) (hZ : ∀ z ∈ Z, gap z 0 ≤ a)
    (hN : (N:ℝ) + kinetic ψ/(2*a)^2 ≤ Z.card) :
    estimate ψ a (rate α A M * volume L) (Orbit.line r (Trio.smooth Z W) T ψ) := by
  intro t u hau hut f g hf hg hk hq
  refine (bound hr hα hψ hi hM hT hA hW (fun p h => (ho p h).mono (hau.trans hut))
    ha hau hL hz hZ hut hf hg hk hq).trans ?_
  have hu := ha.trans_le hau
  have ht := hu.trans_le hut
  have hv := volume_pos L
  rw [mul_comm _ (fee ψ f)]
  apply mul_le_mul_of_nonneg_left _ (fee_nonneg ψ (fun k => (hf k).1))
  have hn := mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ t*(2*a)*volume L/Z.card)
  rw [div_mul_cancel₀ _ hz.ne'] at hn
  have he : t*u*volume L + t*(2*a)*volume L/Z.card*((N:ℝ) + kinetic ψ/(2*a)^2)
      ≤ 10*(t*u*volume L) := by
    linarith only [hn,mul_le_mul_of_nonneg_right hau (show 0 ≤ t*volume L by positivity),
      show 0 ≤ t*u*volume L by positivity]
  rw [cost,rate]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 10^18*factor α ^ 2 * A)) hM.le).trans_eq ?_
  ring

end Fringe
end Moat
