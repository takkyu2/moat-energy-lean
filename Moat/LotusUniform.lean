module

public import Moat.LotusNorm

/-! # Volume of the support of the limiting and averaged columns
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Lotus
open Moat.Spectral Moat.Chords Moat.Shear Moat.Pane
variable {L : ℕ} [NeZero L] {k u v z m j P K l : Site L}
    {X I M J E : Type} [Fintype X] [Fintype I] [Fintype M] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r a d w t b C H δ θ τ σ R : ℝ} {o : Bool} {Z W : Finset (Site L)}
    {μ : Site L → ℝ} {F : Site L → Site L → Site L → ℝ}
    {A : J → Site L → ℝ} {η : Site L → M → E}
    {Y : Site L → E}
local notation "𝑲" => Site L
local notation "𝑽" => volume L
local notation "𝑱" => Axial.Label L
local notation "𝑿" => Wave X
set_option maxHeartbeats 800000
set_option exponentiation.threshold 6000

variable {Q : Site L → Site L × Axial.Label L → E}
    {T : Site L → Site L → E}
local notation "𝛾" => ((-(8*a)*√a:ℝ):ℂ)
local notation "𝖋" => (fun m => 𝛾 * Fennel.coeff a W F k u m)
local notation "𝑷" => (Aster.window Z b θ o)
local notation "𝓞" => (Fennel.output a μ W F 𝑷 Q)

variable {U V G : Site L → Site L → Site L → E} {q : Site L → ℝ} {B : ℝ}
local notation "𝖁" => w^3 * 𝑽^2

variable {β : Transfer.Point → ℝ}
local notation "𝒮" => (Dill.sample w β o (Hyssop.sign o K) (k-K) u)
local notation "𝒮₀" => (Dill.sample w β o (Hyssop.sign o K))
local notation "𝑱₀" => (24*C*w)
local notation "𝑽₀" => (2*C*w)
local notation "𝑾" => (Cloud.pieces L (δ*w))

def ideal (w : ℝ) (β : Transfer.Point → ℝ) (o : Bool)
    (Y : 𝑲 → E) (k u K : 𝑲) :=
  (Dill.sample w β o (Hyssop.sign o K) (k-K) u:ℂ) • fourier Y K

def area (C : ℝ) := 36*(48*C)^2 * (8*(2*C))

theorem area_pos (hc : 0 < C) : 0 ≤ area C := by unfold area;positivity

theorem size (hc : 0 < C) (hw : 0 < w) (hh : 2*𝑱₀ ≤ 1/2) (hl : 1 ≤ 𝑽₀*L)
    (K : 𝑲) :
    (((Fennel.ball 𝑱₀ K ×ˢ shell L 𝑽₀).card:ℝ)) ≤ area C * (𝖁) := by
  rw [card_product,Nat.cast_mul]
  have h₁ := Fennel.count (by positivity) hh (by linarith only [hl] : 1 ≤ 2*𝑱₀*L) K
  have h₂ := shell_card (by positivity) hl
  have hv := volume_pos L
  exact (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)).trans_eq (by unfold area;ring)

theorem uniform (hc : 0 < C) (hw : 0 < w) (hh : 2*𝑱₀ ≤ 1/2) (hl : 1 ≤ 𝑽₀*L)
    (hs : ∀ k u K, U k u K ≠ 0 → Cumin.Near C w K k u)
    (he : ∀ k u K, ‖U k u K‖ ≤ H*‖fourier Y K‖) :
    mass U ≤ area C * (𝖁) * H^2 * ∑ K, ‖fourier Y K‖^2 := by
  rw [sum,mul_sum]
  refine sum_le_sum fun K _ => ?_
  let S := Fennel.ball 𝑱₀ K ×ˢ shell L 𝑽₀
  have ha : (∑ k, ∑ u, ‖U k u K‖^2) = ∑ y ∈ S, ‖U y.1 y.2 K‖^2 := by
    rw [sum_subset (subset_univ S) (by
      rintro ⟨k,u⟩ _ h
      have hz : U k u K = 0 := by
        by_contra hp
        have hj := hs _ _ _ hp
        exact h (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hj.center⟩,mem_shell.mpr hj.upper⟩)
      simp [hz])]
    exact (Fintype.sum_prod_type (fun y : 𝑲 × 𝑲 => ‖U y.1 y.2 K‖^2)).symm
  rw [ha]
  refine (sum_le_sum (g:=fun _ => (H*‖fourier Y K‖)^2) fun _ _ =>
    pow_le_pow_left₀ (norm_nonneg _) (he _ _ _) _).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_assoc _ (H^2),←mul_pow]
  exact mul_le_mul_of_nonneg_right (size hc hw hh hl K) (sq_nonneg _)

end Lotus
end Moat
