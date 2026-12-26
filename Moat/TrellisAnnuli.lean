module

public import Moat.TrellisMask

/-! # The weighted central square from a fully occupied inner square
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

variable {P : Square L} {f g ξ φ : Site L → ℝ}
open Moat.Across

theorem series (hk : Spectral.Symmetric P) (hG : 0 ≤ G) (ht : 0 < τ)
    (hf : UnitMask f) (h₁ : ∀ k, f k ≠ 0 → height k ≤ 4^j*τ)
    (hc : ∀ t, τ ≤ t → t ≤ 4^j*τ → Side.Charged P ψ (shell L t) (G*t)) :
    |bill P (rank f f) - bill P (rank (cut (shell L τ) f) (cut (shell L τ) f))| ≤
      8*G*(√j*√(kinetic ψ)) := by
  have he := Glide.series (j:=j) ht hG (trim_sym hk f) (fun i hi =>
    trim_charge (hc _ (le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num)))
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) ht.le))
    (by positivity) hf)
  rwa [Spectral.level,Spectral.level,trim_rect,trim_rect,cut_eq h₁] at he

theorem central_cut (hφ : ∀ k, height k ≤ τ → φ k = 1)
    (hξ : ∀ k q, height k ≤ τ → height q ≤ τ → P k q ≠ 0 → ξ k * ξ q = 0) :
    bill P (rank (cut (shell L τ) φ) (cut (shell L τ) φ)) -
      bill P (rank (cut (shell L τ) (φ*ξ)) (cut (shell L τ) (φ*ξ))) = level P τ := by
  rw [←rect_bill,←rect_bill,Spectral.level,rect,rect,rect,←sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  have h := mem_shell.mp hk
  have g := mem_shell.mp hq
  by_cases he : P k q = 0
  · simp only [he,mul_zero,sub_zero]
  simp only [rank,Pi.mul_apply,hφ k h,hφ q g,one_mul,hξ k q h g he,zero_mul,sub_zero]

theorem weighted (hk : Spectral.Symmetric P) (hG : 0 ≤ G) (ht : 0 < τ)
    (hf : UnitMask φ) (hw : UnitMask ξ) (h₁ : ∀ k, φ k ≠ 0 → height k ≤ 4^j*τ)
    (hφ : ∀ k, height k ≤ τ → φ k = 1)
    (hξ : ∀ k q, height k ≤ τ → height q ≤ τ → P k q ≠ 0 → ξ k * ξ q = 0)
    (hc : ∀ t, τ ≤ t → t ≤ 4^j*τ → Side.Charged P ψ (shell L t) (G*t)) :
    |bill P (joint φ ξ) - level P τ| ≤ 16*G*(√j*√(kinetic ψ)) := by
  have h₂ : ∀ k, (φ*ξ) k ≠ 0 → height k ≤ 4^j*τ :=
    fun k e => h₁ k (left_ne_zero_of_mul e)
  have hi := series hk hG ht hf h₁ hc
  have hj := series hk hG ht (EdgeMask.unit_mul hf hw) h₂ hc
  rw [mask_identity,←central_cut hφ hξ]
  refine (show ∀ x y u v c : ℝ, |x-u| ≤ c → |y-v| ≤ c →
      |(x-y)-(u-v)| ≤ 2*c from ?_) _ _ _ _ _ hi hj |>.trans_eq ?_
  · intro x y u v c hx hy
    rw [show x-y-(u-v) = (x-u)-(y-v) by ring,two_mul]
    exact (abs_sub ..).trans (add_le_add hx hy)
  · ring

end Trellis
end Moat
