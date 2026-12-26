module

public import Moat.FennelSparse

/-! # A uniform bound on the displaced trimer matrix on a fixed total-momentum fiber
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fennel
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Spectral
variable {L : ℕ} [NeZero L] {k u v m z l j K p q : Site L} {o : Bool}
    {C D w t r a b h θ δ τ x α B σ H R e d : ℝ} {n : ℕ}
    {W X S Z : Finset (Site L)} {μ : Site L → ℝ}
    {β : Transfer.Point → ℝ} {F : Site L → Site L → Site L → ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y : Site L → E} {T : Site L → Site L → Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

def quota (D H : ℝ) := 144^3 * 8 * D^7 * H

def cap (L : ℕ) (w H : ℝ) := H*volume L / (w^2 * volume L)^3

theorem fiber (hw : 0 < w) (hd : 0 < D) (hh : 2*(D*w) ≤ 1/2)
    (hl : 1 ≤ D*w*L) (hH : 0 ≤ H)
    {A : 𝑲 × 𝑲 → 𝑲 × 𝑲 → ℂ}
    (hf : ∀ k u z m, A (k,u) (z,m) ≠ 0 →
      gap k m ≤ D*w ∧ gap z (K-k) ≤ D*w ∧ height u ≤ D*w ∧
      ‖A (k,u) (z,m)‖^2 ≤ cap L w H) :
    Chive.Bound A (quota D H*w*𝑽^2) := by
  have hv := volume_pos L
  have hc (k : 𝑲) := count (by positivity : 0 < D*w) hh
    (by linarith only [hl] : 1 ≤ 2*(D*w)*L) k
  have hs := shell_card (by positivity : 0 ≤ D*w) hl
  let s : 𝑲 × 𝑲 → Finset (𝑲 × 𝑲) := fun y => ball (D*w) (K-y.1) ×ˢ ball (D*w) y.1
  let p : 𝑲 × 𝑲 → Finset (𝑲 × 𝑲) := fun i => ball (D*w) i.2 ×ˢ shell L (D*w)
  have he : quota D H*w*𝑽^2 = (36*(2*(D*w))^2*𝑽)^2 *
      (36*(2*(D*w))^2*𝑽 * (8*(D*w)*𝑽)) * cap L w H := by
    rw [quota,cap]
    field_simp
    ring
  rw [he]
  refine sparse (s:=s) (p:=p) (by positivity) (by positivity)
    (by unfold cap;positivity) ?_ ?_ ?_
  · intro y
    dsimp only [s]
    rw [card_product,Nat.cast_mul,sq (36*_ * _)]
    exact mul_le_mul (hc _) (hc _) (Nat.cast_nonneg _) (by positivity)
  · intro i
    dsimp only [p]
    rw [card_product,Nat.cast_mul]
    exact mul_le_mul (hc _) hs (Nat.cast_nonneg _) (by positivity)
  rintro ⟨k,u⟩ ⟨z,m⟩ hh
  obtain ⟨hk,hz,hu,ha⟩ := hf k u z m hh
  exact ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hz⟩,
    mem_filter.mpr ⟨mem_univ _,(gap_comm m k).trans_le hk⟩⟩,
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hk⟩,mem_shell.mpr hu⟩,ha⟩

end Fennel
end Moat
