module

public import Moat.TrellisOuter
public import Moat.TrellisRect
public import Moat.TrellisThin

/-! # Outer returns with a one-sided radial restriction
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Trellis
open Moat.Chords Moat.Shear Moat.Fringe
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
variable {F : Site L → Site L → J → ℝ} {i : J}
open Moat.Track
variable {H : ℕ} {Z S R : Finset (Site L)}
open Moat.Spectral Moat.Dual Moat.Localized
variable {Y : Finset (Site L)} {U : Site L → J → ℝ}
    {W : Site L → Site L → J → ℝ} {a b D : ℝ}
variable {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)}
    {M : Family L Unit J} {h E G : ℝ}
open Moat.Cloud
variable {X Y' : VectorMask L Unit J} {u τ T K ρ : ℝ} {j m n : ℕ}


open Moat.Patchwork

variable (hw : Data α η A C d F) (hs : ∀ k l, Sparse B (F k l))
    (hp : 0 ≤ D) (hD : Patchwork.weight α C B ≤ D^2)
    (hψ : State σ N ψ) (hm : Free M) (hE : 0 ≤ E) (hn : bound N ψ h E)
    (hh : 0 < h) (hl : 1 ≤ h*L)

def outerCost (L : ℕ) (α A D E a b : ℝ) :=
  rate L α D E a + gain α * √(A*π) * fee a b E * √(volume L)

theorem outer_nonneg (L : ℕ) (α A b : ℝ) (hp : 0 ≤ D) (hE : 0 ≤ E) (ha : 0 < a) :
    0 ≤ outerCost L α A D E a b := by
  refine add_nonneg (rate_pos L α hp hE ha.le) ?_
  have := gain_pos α
  have := fee_nonneg ha hE b
  positivity

include hw hs hp hD hψ hm hE hn hh hl

theorem outer (hu : h ≤ u) (ha : u ≤ a) (ha' : a ≤ 1/20) (hu₀ : 14*u ≤ a)
    (hat : a ≤ t) (hb : 0 < b) (hba : b ≤ a) (hbl : 1 ≤ b*L) (hA : 0 ≤ A) :
    Narrow (bundle ψ M (placed α C u F 8)) ψ t b (outerCost L α A D E a b*t) := by
  intro S R hS hR
  have hi := change_far hw hs hp hD hψ hm hE hn hh hl hu ha ha' hat (hu₀.trans hat)
    S R hS (hR.trans (shell_mono L (hba.trans hat)))
  have hj := thin hw (hu.trans ha) ha' hh hl hat hb (hba.trans hat) hbl hψ hm hE hn hA hS hR
  rw [rect_bundle_sub] at hi
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hi)).trans ?_
  refine (add_le_add le_rfl hj).trans_eq ?_
  unfold outerCost
  ring

theorem exterior {f g : Site L → ℝ} (hu : h ≤ u) (ha : u ≤ a) (ha' : a ≤ 1/20)
    (hu₀ : 14*u ≤ a) (hb : 0 < b) (hba : b ≤ a) (hbl : 1 ≤ b*L) (hA : 0 ≤ A)
    (hf : Across.UnitMask f) (hg : Across.UnitMask g)
    (hx : ∀ k, height k ≤ a → f k = 0) (hq : ∀ q, g q ≠ 0 → height q ≤ b)
    (hm₀ : 3 ≤ 4^m*a) :
    |bill (bundle ψ M (placed α C u F 8)) (rank f g)| ≤
      4 * outerCost L α A D E a b * (√m*√(kinetic ψ)) := by
  have ha₀ := hh.trans_le (hu.trans ha)
  exact outer_sum ha₀ (outer_nonneg L α A b hp hE ha₀) hf hg hx hq
    (fun _ ht => outer hw hs hp hD hψ hm hE hn hh hl hu ha ha' hu₀ ht hb hba hbl hA) hm₀

end Trellis
end Moat
