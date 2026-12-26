module

public import Moat.QuinceLimit
public import Moat.AcornProduct

/-! # Restoring the original box volume at subleading precision
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Quince
open Moat.Dilute
variable {b e k ξ H y v w n t z E m p A B K u Z : ℝ}
local notation "𝑰" => Contour.phaseI
local notation "𝙘" => (Contour.contactD*Contour.phaseI^2)
local notation "𝒆" => (y^(-8:ℤ))
local notation "𝒓" => (1+𝒆)
local notation "𝜀" => (32*𝒆+y^(-4:ℤ))
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1200000

local notation "𝒛" => Chestnut.amount A B y
local notation "𝓗" => (w/n*v)
local notation "𝓕" => ((1+10*𝒆)/2*v)
local notation "𝒑" => (Chestnut.price A y/w)
local notation "𝛀" => (𝒑*𝓕+𝒆/w*v+𝒓^2*(B*𝓗))

theorem volume_scale (hw : 0 < w) (hv : 0 < v) (hy : 0 < y)
    (he : n = w^2*y^2) (A B : ℝ) :
    Chestnut.price A y/w*𝓕+𝒆/w*v+𝒓^2*(B*𝓗) = y^2*Chestnut.amount A B y*𝓗 := by
  have h : (Chestnut.price A y/w*𝓕+𝒆/w*v+𝒓^2*(B*𝓗))*w/v =
      Chestnut.amount A B y := Acorn.volume_factor hw hv hy he
  rw [←h,he]
  field_simp

theorem restore (hb : 0 < b) (hw : 0 < w) (hv : 0 < v) (hy : 0 < y)
    (he : n = w^2*y^2) (ht : t^2 ≤ 𝒆)
    (hc : cost b ξ 𝒆 (𝒆*y^2) 𝒛 ≤ 𝒓^2*extra b ξ) :
    Seaweed.mark 𝒓 b (Spruce.price 𝒓 𝒆 ξ*𝓗) (𝒆*𝓗) t (ξ*𝓗) (𝒆/w*v) 𝛀 ≤
      𝒑*𝓕+𝒆/w*v+𝒓^2*((B+extra b ξ)*𝓗) := by
  have hn : 0 < n := by rw [he];positivity
  have hH : 0 ≤ 𝓗 := by positivity
  have eq : 𝒆/w*v = 𝒆*y^2*𝓗 := by rw [he];field_simp
  have h := scale hb (by positivity : 0 ≤ 𝒆) hH ht (volume_scale hw hv hy he A B) ξ
  rw [←eq] at h
  refine h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hH)).trans_eq ?_)
  ring

theorem exclude {c : ℝ} (hn : 0 < n) (hb : 0 < b) (hw : 0 < w) (hv : 0 < v)
    (hy : 0 < y) (he : n = w^2*y^2) (ht : t^2 ≤ 𝒆)
    (hc : cost b ξ 𝒆 (𝒆*y^2) 𝒛 ≤ 𝒓^2*extra b ξ)
    (hcut : 𝜀 < 1/2 ∧ Chestnut.amount A (B+extra b ξ) y *
      (1/𝑰+K/y^2) < (1/2-𝜀)^2)
    (h : n*v/2 ≤ √(Seaweed.mark 𝒓 b (Spruce.price 𝒓 𝒆 ξ*𝓗) (𝒆*𝓗) t (ξ*𝓗) (𝒆/w*v) 𝛀) *
      √c + 𝜀*(n*v)) : n^2*w*(1/𝑰+K/y^2)*v < c := by
  by_contra! hg
  have hh := restore hb hw hv hy he ht hc
  have hm := h.trans (add_le_add
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hh) (sqrt_nonneg c)) le_rfl)
  have h₀ := Acorn.product hn hw hv hcut.1 hm hg
  rw [Acorn.volume_factor hw hv hy he] at h₀
  exact hcut.2.not_ge h₀

end Quince
end Moat
