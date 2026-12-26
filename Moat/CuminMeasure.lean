module

public import Moat.CuminRegion

/-! # Cost of a pointwise trimer error on an endpoint disk and a remote shell
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cumin
open Moat.Chords Moat.Shear Moat.Tray Moat.Pane Moat.Spectral
variable {L : ℕ} [NeZero L] {k u v m z l j K p q : Site L} {o i : Bool}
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

local notation "𝒦" => (k+u+v)
local notation "𝓕" => (Dahlia.model b h o W Y)

local notation "𝓜" => (Fennel.prune S b θ o (Dahlia.model b h o W Y))
local notation "𝓓" => (fun m => Dill.blend X n (Dill.raw C w θ β o m))
local notation "𝒟" => (Dill.sample w β o (Hyssop.sign o 𝒦) (k-𝒦) u)

open Moat.Fennel Moat.PairLog
variable {s : ℝ} {U V : Site L → Site L → Site L → E}
local notation "𝑱₀" => (24*C*w)
local notation "𝑾" => (Cloud.pieces L (δ*w))
local notation "𝑽₀" => (2*C*w)

def constant (C : ℝ) := 36*(48*C)^2 * (8*(2*C)) * (2*C)^2

theorem volume_bound (hc : 0 < C) (hw : 0 < w)
    (hh : 2*𝑱₀ ≤ 1/2) (hl : 1 ≤ 𝑽₀*L) (K : 𝑲) :
    (((ball 𝑱₀ K ×ˢ shell L 𝑽₀).card : ℝ)) * (2*C/w)^2 ≤
      constant C*w*𝑽^2 := by
  rw [card_product,Nat.cast_mul]
  have h₁ := count (by positivity) hh (by linarith only [hl] : 1 ≤ 2*𝑱₀*L) K
  have h₂ := shell_card (by positivity) hl
  have hv := volume_pos L
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (Nat.cast_nonneg _)
    (by positivity)) (sq_nonneg (2*C/w))).trans_eq ?_
  unfold constant
  field_simp
  ring

theorem measure (hc : 0 < C) (hw : 0 < w)
    (hh : 2*𝑱₀ ≤ 1/2) (hl : 1 ≤ 𝑽₀*L)
    (hf : ∀ k u v, U k u v ≠ 0 → Near C w (k+u+v) k u)
    (hp : ∀ k u v, ‖U k u v‖ ≤ t*‖fourier Y (k+u+v)‖) (σ : ℝ) :
    bill σ U ≤ constant C*w*𝑽^2*t^2 * ∑ K, ‖fourier Y K‖^2 := by
  rw [Fennel.bill_sum,mul_sum]
  refine sum_le_sum fun K _ => ?_
  let S := ball 𝑱₀ K ×ˢ shell L 𝑽₀
  have he (k u : 𝑲) : k+u+(K-(k+u))=K := by abel
  rw [←sum_subset (subset_univ S) (by
    rintro ⟨k,u⟩ _ ha
    have hh : U k u (K-(k+u)) = 0 := by
      by_contra hu
      have h := hf k u (K-(k+u)) hu
      rw [he] at h
      exact ha (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.center⟩,mem_shell.mpr h.upper⟩)
    simp [hh])]
  refine (sum_le_sum (g:=fun _ => (2*C/w)^2 * (t*‖fourier Y K‖)^2) ?_).trans ?_
  · rintro ⟨k,u⟩ _
    dsimp only
    by_cases ha : U k u (K-(k+u)) = 0
    · rw [ha,smul_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      positivity
    rw [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt (Lime.prop_pos ..)]
    have h₁ := hp k u (K-(k+u))
    rw [he] at h₁
    exact mul_le_mul (floor hc hw (hf _ _ _ ha) σ _)
      (pow_le_pow_left₀ (norm_nonneg _) h₁ _) (sq_nonneg _) (sq_nonneg _)
  rw [sum_const,nsmul_eq_mul,←mul_assoc,mul_pow t,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (volume_bound hc hw hh hl K)
    (sq_nonneg _)) (sq_nonneg _)

end Cumin
end Moat
