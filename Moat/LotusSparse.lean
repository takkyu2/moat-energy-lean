module

public import Moat.LotusScale

/-! # Fiber bound for cell errors in the four-leg cost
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

open Moat.Fennel
local notation "𝒬" => (Cloud.pieces L (δ*w))
local notation "𝒜" => (9*C*w)
local notation "𝔓" => (144*(9*C)^2)
local notation "𝓗" => (1024*C^2/δ^2)
local notation "𝓒" => (𝓗/(w^2*𝑽))

def price (C δ : ℝ) := (144*(9*C)^2)^2 * (8*(9*C)) * (1024*C^2/δ^2)

theorem price_nonneg (hc : 0 < C) (δ : ℝ) : 0 ≤ price C δ := by
  unfold price; positivity

def matrix (W : Finset 𝑲) (F : 𝑲 → 𝑲 → 𝑲 → ℝ) (y : 𝑲 × 𝑲) (m : 𝑲) : ℂ :=
  ((F m y.1 y.2/Dill.total W:ℝ):ℂ)

theorem entry (hw : 0 < w) (hδ : 0 < δ) (hW : Frame (δ*w) 𝒬)
    (hh : |F m k u| ≤ C) : ‖matrix 𝒬 F (k,u) m‖^2 ≤ 𝓒 := by
  have hv := volume_pos L
  have he := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at he
  rw [matrix,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow]
  refine (div_le_div₀ (sq_nonneg C) he (by positivity) (Dill.total_sq hW)).trans_eq ?_
  field_simp

theorem bound (hc : 0 < C) (hw : 0 < w) (hδ : 0 < δ) (hW : Frame (δ*w) 𝒬)
    (ht : 2*𝒜 ≤ 1/2) (hl : 1 ≤ 𝒜*L)
    (hf : ∀ m k u, F m k u ≠ 0 → Dill.Zone C w θ o m k u)
    (hh : ∀ m k u, |F m k u| ≤ C) :
    Chive.Bound (matrix 𝒬 F) (price C δ * w^3 * 𝑽^2) := by
  have hv := volume_pos L
  have hb (k : 𝑲) : ((Fennel.ball 𝒜 k).card:ℝ) ≤ 𝔓*w^2*𝑽 :=
    (Fennel.count (by positivity) ht (by linarith only [hl]) k).trans_eq (by ring)
  have h₁ := shell_card (by positivity) hl
  have he : price C δ * w^3 * 𝑽^2 =
      (𝔓*w^2*𝑽)*((𝔓*w^2*𝑽)*(8*𝒜*𝑽))*𝓒 := by
    unfold price
    field_simp
  rw [he]
  refine Fennel.sparse (s:=fun y => Fennel.ball 𝒜 y.1)
    (p:=fun m => Fennel.ball 𝒜 m ×ˢ shell L 𝒜)
    (by positivity) (by positivity) (by positivity) (fun _ => hb _) ?_ ?_
  · intro m
    rw [card_product,Nat.cast_mul]
    exact mul_le_mul (hb _) h₁ (Nat.cast_nonneg _) (by positivity)
  rintro ⟨k,u⟩ m hm
  have h := hf m k u (fun he => hm (by simp [matrix,he]))
  have hk : gap k m ≤ 𝒜 := by linarith only [h.near]
  have hu : height u ≤ 𝒜 := by linarith only [h.top,mul_pos hc hw]
  exact ⟨mem_filter.mpr ⟨mem_univ _,(gap_comm m k).trans_le hk⟩,
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hk⟩,mem_shell.mpr hu⟩,
    entry hw hδ hW (hh m k u)⟩

end Lotus
end Moat
