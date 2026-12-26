module

public import Moat.TulipSum

/-! # Integral diagonal and scalar off-diagonal terms for the substituted physical source
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tulip
open Moat.Chords Moat.Shear Moat.Spectral Moat.Loam Moat.Wren Moat.Flax
open Moat.Cress Moat.Ribbon
variable {L : ℕ} [NeZero L] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v P ζ k l : Site L} {o : Bool} {p w n e r t a b ε θ H α B σ : ℝ}
    {U : Site L → Site L → E} {Y : Bool → Site L → E} {z : Quill.Size}
local notation "𝑉" => volume L
local notation "𝑶" => Loam.cut p w
local notation "𝑾" => Cress.weight p w
local notation "𝑴" => (∑ o, ∑ ζ, ‖fourier (Y o) ζ‖^2)
local notation "𝑹" => Flax.model p w n Y

open Moat.LZ
variable {x y : ℝ} {f g : Bool → Site L → ℝ}
local notation "𝒘" => z.w
local notation "𝜎" => z.σ
local notation "𝑺" => score Y
local notation "𝑼" => Flax.model p z.w n Y
local notation "𝓔" => (8/p*Cress.drift p z + (8*(x^6*π) + Cress.deficit p LZ.first))
local notation "𝓧" => Tulip.cross z.σ p z.w

theorem score_le (h : ∀ o ζ, fourier (Y o) ζ ≠ 0 → f o ζ ≤ a) :
    score Y f ≤ a*𝑴 := by
  rw [score,sum_comm]
  simp only [mul_sum]
  refine sum_le_sum fun o _ => sum_le_sum fun ζ _ => ?_
  by_cases he : fourier (Y o) ζ = 0
  · simp [he]
  exact mul_le_mul_of_nonneg_right (h o ζ he) (sq_nonneg _)

theorem score_near (h : ∀ o ζ, fourier (Y o) ζ ≠ 0 → |f o ζ-a| ≤ b) :
    |score Y f - a*𝑴| ≤ b*𝑴 := by
  rw [score,sum_comm]
  simp only [mul_sum,←sum_sub_distrib,←sub_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun o _ => ?_)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun ζ _ => ?_)
  by_cases he : fourier (Y o) ζ = 0
  · simp [he]
  rw [abs_mul,abs_of_nonneg (sq_nonneg ‖fourier (Y o) ζ‖)]
  exact mul_le_mul_of_nonneg_right (h o ζ he) (sq_nonneg _)

theorem exact_sum (hs : Active (z.θ/64) 𝒘 Y) (hw : 𝒘 ≤ 1/4) (ht : z.θ/64 ≤ 1/8)
    (hp : 0 < p) (hn : 0 < n) (hw' : 0 < 𝒘) :
    Loam.remainder z 𝑼 = 𝒘/(8*n^2)*(𝑺 (part z p)+𝑺 𝓧) := by
  rw [mul_add,←axis hs hw ht hp hn hw',←trade hs hw ht hp hn hw' 𝜎]
  rfl

theorem result (s : Quill.Mesh L z) (hp : 0 < p) (hp' : p ≤ 1) (hα : 8*z.α ≤ p^6)
    (hσ : 𝜎 ≤ p^6*𝒘) (hB : z.B*𝒘 ≤ z.totalWidth) (hb : 1/p ≤ z.B)
    (h : Scale x L (p^6) (1/p) 𝒘) (ht : z.θ/64 ≤ x^360)
    (hn : 0 < n) (hs : Active (z.θ/64) 𝒘 Y) :
    |Loam.remainder z 𝑼 - 𝒘/(8*n^2)*(2*B₁*𝑴 + 𝑺 𝓧)| ≤
      𝒘/(8*n^2)*(𝓔*𝑴) := by
  have hh := Flax.limits s
  have hw := s.width
  have ht' : z.θ/64 ≤ 1/8 := by linarith only [hh.1,s.margin]
  have hw' : 𝒘 ≤ 1/4 := by linarith only [s.w_le,hB,hh.2.2.1,s.margin,hh.1]
  rw [exact_sum hs hw' ht' hp hn hw,←mul_sub,add_sub_add_right_eq_sub,
    abs_mul,abs_of_pos (by positivity : 0 < 𝒘/(8*n^2))]
  exact mul_le_mul_of_nonneg_left (score_near fun o ζ hζ =>
    Cress.result s hp hp' hα hσ hB hb (hs o ζ hζ).1 (hs o ζ hζ).2 h ht) (by positivity)

end Tulip
end Moat
