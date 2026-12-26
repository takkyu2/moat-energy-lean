module

public import Moat.TrackCover

/-! # A rectangular test with constants uniform in box size
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Track
open Moat.Chords Moat.Localized Moat.Spectral Moat.Dual
variable {L H : ℕ} [NeZero L] {I : Type} [Fintype I]
    {c p k q z : Site L} {Z S R : Finset (Site L)}
    {T : Family L Unit I} {ψ : Wave (Site L)}
    {a b d r t s u v w A D : ℝ}


variable {C : Site L → Finset (Site L)} {W : Site L → Site L → I → ℝ}
    {e : Site L → ℝ} {B : ℝ}


theorem charge_bound (hh : Grid L H u) (ht : 0 < t) (hl : 1 ≤ t*L)
    (htu : t ≤ u) (hr : R ⊆ shell L t) (hz : 0 < (Z.card:ℝ)) (hm : Free T)
    (hu : ‖ψ‖ = 1) (hb : 1 ≤ b) (hd : 0 < d) (hL : 1 ≤ d*L)
    (hc : ∀ p, Cluster (Visible Z S R W p) b u) (hA : 0 ≤ A)
    (hw : ∀ p q, Visible Z S R W p q → ∀ c, Offset H c q → Control H W p c A)
    (ha : ∀ z ∈ Z, ∀ q ∈ R, gap (q-z) q ≤ 64*u ∧ height (q-z) ≤ height q+d) :
    (rect (bundle ψ T (smear Z (mask W))) S R)^2 ≤
      occ ψ S * (10^18*b^2*A*(u*t*volume L +
        u*d*volume L/Z.card*(occ ψ R + kinetic ψ/d^2))) := by
  have hv := volume_pos L
  have h₁ := ht.trans_le htu
  have he := charge ψ R d
  have h₂ := occ_nonneg ψ R
  have h₃ := kinetic_nonneg ψ
  have h₄ := hl.trans (mul_le_mul_of_nonneg_right htu (Nat.cast_nonneg L))
  refine (apply_grid hh ht hl htu hr hz hm hu hb hc hA hw
    (cover hh hd h₁ hL h₄ hz ha)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (occ_nonneg ψ S)
  rw [total]
  have hw' := mul_le_mul_of_nonneg_left he
    (show 0 ≤ b^2*A*(u*d*volume L/Z.card) by positivity)
  rw [show 512000*u*d*volume L/Z.card = 512000*(u*d*volume L/Z.card) by ring]
  linarith only [hw',show 0 ≤ b^2*A*(u*d*volume L/Z.card)*(occ ψ R + kinetic ψ/d^2)
    by positivity,show 0 ≤ b^2*A*(u*t*volume L) by positivity]

omit [NeZero L] in
theorem fixed (H : ℕ) (p c : Site L) (U : Site L → I → ℝ)
    (hA : 0 ≤ A) (hu : ∑ i, U p i^2 ≤ A) :
    Control H (fun p _ i => U p i) p c A := by
  intro x y
  by_cases hx : x.2 = true
  · simpa [diff,delta,hx] using hA
  by_cases hy : y.2 = true
  · simpa [diff,delta,hx,hy] using hA
  simpa [diff,delta,hx,hy] using hu

theorem multiplier (ht : 0 < t) (hl : 1 ≤ t*L) (htu : t ≤ u)
    (hr : R ⊆ shell L t) (hz : 0 < (Z.card:ℝ)) (hm : Free T)
    (hu : ‖ψ‖ = 1) (hb : 1 ≤ b) (hd : 0 < d) (hL : 1 ≤ d*L)
    (U : Site L → I → ℝ)
    (hc : ∀ p, Cluster (Visible Z S R (fun p _ i => U p i) p) b u) (hA : 0 ≤ A)
    (hw : ∀ p, ∑ i, U p i^2 ≤ A)
    (ha : ∀ z ∈ Z, ∀ q ∈ R, gap (q-z) q ≤ 64*u ∧ height (q-z) ≤ height q+d) :
    (rect (bundle ψ T (smear Z (Lens.raw U))) S R)^2 ≤
      occ ψ S * (10^18*b^2*A*(u*t*volume L +
        u*d*volume L/Z.card*(occ ψ R + kinetic ψ/d^2))) := by
  obtain ⟨H,hh⟩ := grid (ht.trans_le htu)
    (hl.trans (mul_le_mul_of_nonneg_right htu (Nat.cast_nonneg L)))
  exact charge_bound (W:=fun p _ i => U p i) (S:=S) (R:=R) (A:=A) hh ht hl htu hr hz hm hu hb hd hL hc hA
    (fun p _ _ c _ => fixed H p c U hA (hw p)) ha

end Track
end Moat
