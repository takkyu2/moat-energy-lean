module

public import Moat.FringeRecord
public import Moat.FringeFit
public import Moat.CloudSquare

/-! # Transverse bound at arbitrary radial and smoothing scales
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


def cost (α A M t u a : ℝ) (Z : Finset (Site L)) (ψ : Wave (Site L)) (N : ℕ) :=
  10^18 * factor α ^ 2 * A * (t*u*volume L +
    t*(2*a)*volume L/Z.card*((N:ℝ) + kinetic ψ / (2*a)^2)) * M

theorem box (hr : 1 < r) (hα : 0 < α) (hψ : State σ N ψ)
    (hi : ∀ y j, idle r (T y j)) (hM : 0 < M)
    (hT : ∀ y v, ∑ j, ‖T y j v‖^2 ≤ M*‖v‖^2)
    (hA : 0 ≤ A) (hW : ∀ p, ∑ j, W p j ^ 2 ≤ A)
    (ho : ∀ p, W p ≠ 0 → Origin α t p)
    (ha : 0 < a) (ha' : a ≤ t) (hL : 1 ≤ a * L)
    (hz : 0 < (Z.card:ℝ)) (hZ : ∀ z ∈ Z, gap z 0 ≤ a)
    (hu : 0 < u) (hu' : u ≤ t) (hl : 1 ≤ u * L)
    (hS : ∀ k ∈ S, height k ≤ t) (hR : ∀ q ∈ R, height q ≤ u) :
    rect (Orbit.line r (Trio.smooth Z W) T ψ) S R ^ 2 ≤
      occ ψ S * cost α A M t u a Z ψ N := by
  have ht := ha.trans_le ha'
  have hc (p : Site L) :
      Track.Cluster (Track.Visible Z S R (fun p _ i => W p i) p) (factor α) t := by
    refine cluster (p:=p) hα ht.le fun q hq => ?_
    obtain ⟨hq,k,hk,z,hz,rfl,i,hi⟩ := hq
    refine ⟨ho _ (fun he => hi (congrFun he i)),(hR q hq).trans hu',k,hS k hk,?_⟩
    have hx := gap_shift z 0 (k+q)
    rw [zero_add,add_comm z] at hx
    linarith only [hx,hZ z hz,ha']
  have hx (z : Site L) (hz : z ∈ Z) (q : Site L) (_ : q ∈ R) :
      gap (q-z) q ≤ 64*t ∧ height (q-z) ≤ height q+2*a := by
    constructor <;> linarith only [Cloud.gap_back q z,hZ z hz,ha',ha,change_g (q-z) q]
  have h := Track.multiplier hu hl hu' (fun q hq => mem_shell.mpr (hR q hq))
    hz (free hr hM hi hT) hψ.unit (factor_min α) (by positivity) (by linarith only [hL])
    W hc hA hW hx
  simp only [rect,read,←mul_sum,mul_pow (√M)⁻¹,inv_pow,sq_sqrt hM.le] at h
  rw [inv_mul_le_iff₀ hM] at h
  rw [cost,mul_comm _ M,mul_left_comm _ M]
  have hv := volume_pos L
  have hp := occ_nonneg ψ S
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_left _ hM.le
  gcongr
  exact occ_le hψ R

theorem bound (hr : 1 < r) (hα : 0 < α) (hψ : State σ N ψ)
    (hi : ∀ y j, idle r (T y j)) (hM : 0 < M)
    (hT : ∀ y v, ∑ j, ‖T y j v‖^2 ≤ M*‖v‖^2)
    (hA : 0 ≤ A) (hW : ∀ p, ∑ j, W p j ^ 2 ≤ A)
    (ho : ∀ p, W p ≠ 0 → Origin α t p)
    (ha : 0 < a) (ha' : a ≤ u) (hL : 1 ≤ a * L)
    (hz : 0 < (Z.card:ℝ)) (hZ : ∀ z ∈ Z, gap z 0 ≤ a)
    (hu : u ≤ t)
    (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) (hg : ∀ k, 0 ≤ g k ∧ g k ≤ 1)
    (hS : ∀ k, f k ≠ 0 → height k ≤ t) (hR : ∀ q, g q ≠ 0 → height q ≤ u) :
    Orbit.test r (Trio.smooth Z W) T (rank f g) ψ ^ 2 ≤
      fee ψ f * cost α A M t u a Z ψ N := by
  refine fractional hf hg fun S R hs hr' => box hr hα hψ hi hM hT hA hW ho ha (ha'.trans hu)
    hL hz hZ (ha.trans_le ha') hu
    (hL.trans (mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg _))) ?_ ?_
  · exact fun k h => hS k (hs k h)
  · exact fun q h => hR q (hr' q h)

end Fringe
end Moat
