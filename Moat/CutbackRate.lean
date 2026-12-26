module

public import Moat.CutbackLine

/-! # Explicit density-scaled prices for the two radial widths
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Cutback
open Moat.Chords Moat.Patchwork
variable {L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {k l v q p : Site L} {α η A C B d t r : ℝ}
open Moat.Spectral Moat.Dual Moat.Localized Moat.Cloud
variable {I : Type} [Fintype I] {P Q X Y E h D : ℝ} {z : Site L}
    {f : I → Site L → ℝ} {g : J → Site L → ℝ}
    {N : ℕ} {σ : Repulsion} {ψ : Wave (Site L)} {S R : Finset (Site L)}
variable {a b R₁ R₂ : ℝ} {M : Family L I J}
open Moat.Ascent
variable {x Z₀ Λ H B₀ c : ℝ}

theorem fee_eq (L N : ℕ) (ke r : ℝ) (hh : 0 < h) :
    Ladder.fee L r (√ke) (√N) h = toll L N ke r h h := by
  unfold Ladder.fee toll
  congr 1
  rw [add_div,show √(r*volume L)*√h/h = √(r*volume L)/√h by
    rw [div_eq_div_iff (by positivity) (by positivity),mul_assoc,←sq,sq_sqrt hh.le]]

def scale (H c r a b : ℝ) := √H*c*((√(r*a)+c)/b)

theorem scaled (s : Zone x Z₀) (hH : 0 ≤ H) (hc : 0 < c)
    (hr : 0 ≤ r) (ha : 0 < a) (hb : 0 < b)
    (hn : √N ≤ c*x^2*√(volume L)) (hk : √(kinetic ψ) ≤ c*x^5/Z₀*√(volume L)) :
    √(H/(x^2*Z₀^2)) * toll L N (kinetic ψ) (r*x^2*Z₀^2)
      (a*Ascent.width x Z₀) (b*Ascent.width x Z₀) ≤
        scale H c r a b*x^4*volume L := by
  have hx := s.pos
  have hz := s.zpos
  have hv := volume_pos L
  have hw := s.width_pos
  have he : √(r*x^2*Z₀^2*volume L)*√(a*Ascent.width x Z₀) =
      √(r*a)*x^2*√(volume L) := by
    rw [←sqrt_mul (by positivity),Ascent.width]
    rw [show r*x^2*Z₀^2*volume L*(a*(x^2/Z₀^2)) = r*a*(x^2)^2*volume L by field_simp]
    rw [sqrt_mul (by positivity),sqrt_mul (by positivity),sqrt_sq (sq_nonneg _)]
  rw [toll,he,sqrt_div hH,sqrt_mul (sq_nonneg _),sqrt_sq hx.le,sqrt_sq hz.le]
  calc
    _ ≤ √H/(x*Z₀)*(c*x^5/Z₀*√(volume L)*
        ((√(r*a)*x^2*√(volume L)+c*x^2*√(volume L))/(b*Ascent.width x Z₀))) := by gcongr
    _ = _ := by
      rw [scale,Ascent.width]
      conv => rhs; arg 2; rw [←sq_sqrt hv.le]
      field_simp

def price (H c A R₁ R₂ Λ B₀ : ℝ) :=
  160*A*scale H c R₂ Λ Λ + 20*A*scale H c R₁ Λ B₀

theorem scaled_cost (s : Zone x Z₀) (hH : 0 ≤ H) (hC : 0 < C) (hA : 0 ≤ A)
    (hr : 0 ≤ R₁) (hr' : 0 ≤ R₂) (ha : 0 < Λ) (hb : 0 < B₀)
    (hn : (N:ℝ) ≤ C*x^4*volume L) (hk : kinetic ψ ≤ C*x^10/Z₀^2*volume L) :
    √(H/(x^2*Z₀^2)) * (2*cost L N (kinetic ψ) A (R₁*x^2*Z₀^2) (R₂*x^2*Z₀^2)
      (Λ*Ascent.width x Z₀) (B₀*Ascent.width x Z₀)) ≤
        price H (1+C) A R₁ R₂ Λ B₀*x^4*volume L := by
  obtain ⟨_,hn',hk'⟩ := resources s hC le_rfl hn hk
  have hx := s.width_pos
  have he := scaled s hH (by positivity) hr' ha ha hn' hk'
  have ht := scaled s hH (by positivity) hr ha hb hn' hk'
  rw [cost,fee_eq L N _ _ (mul_pos ha hx),price]
  convert add_le_add (mul_le_mul_of_nonneg_left he
    (show 0 ≤ 160*A by positivity)) (mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 20*A by positivity)) using 1 <;> ring

end Cutback
end Moat
