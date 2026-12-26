module

public import Moat.FringeRemainder

/-! # Uniform absorption of the weighted normal cost at the smoothing scale
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Fringe
open Moat.Chords Moat.Mirror Moat.Spectral
variable {L N : ℕ} [NeZero L] {k q p : Site L} {Z S R : Finset (Site L)}
    {x z α t u a b r d A M C : ℝ} {ψ : Wave (Site L)} {f g : Site L → ℝ}

variable {K : Square L} {β ε δ ρ : ℝ}


open Moat.Ascent Moat.Belt

theorem capacity (s : Zone x z) (ha : 0 < a) (hC : 0 < C)
    (hx : 1 ≤ (2*a)^2*z) (hy : 2048*C ≤ a^2*z)
    (he : a*x^2*z^2 ≤ 1/20)
    (hn : (N:ℝ) ≤ C*x^4*volume L) (hE : kinetic ψ ≤ C*x^10/z^2*volume L) :
    (N:ℝ) + kinetic ψ / (2*(a*x^2*z^2))^2 ≤ (Belt.patch L a x z).card := by
  have hx' := s.pos
  have hz := s.zpos
  have hv := volume_pos L
  have h₁ : C*x^10/z^2*volume L / (2*(a*x^2*z^2))^2 ≤ C*x^4*volume L := by
    have hh := hx.trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ s.one (by decide : 6 ≠ 0)) (sq_nonneg _))
    field_simp
    linarith only [hh,pow_le_one₀ (n:=2) hx'.le s.tiny]
  have h₂ := hy.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ s.one
    (by decide : 4 ≠ 0)) (sq_nonneg _))
  refine (add_le_add hn ((div_le_div_of_nonneg_right hE (sq_nonneg _)).trans h₁)).trans ?_
  refine le_trans ?_ (Cloud.part_bound (L:=L) (by positivity) he).1
  linarith only [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ x^4*volume L)]

theorem choose (he : 0 < ε) (hC : 0 ≤ C) (ht : 0 < t) (β : ℝ) :
    ∃ ρ : ℝ, 1 ≤ ρ ∧ ∀ᶠ z : ℝ in atTop,
      price (count ε z) ε β ρ * C ≤ t^2*z^4 := by
  let D := 1/log (1+ε)+1
  let ρ := max 1 (288*D*C/t^2)
  have hr : 1 ≤ ρ := le_max_left ..
  have hr' := zero_lt_one.trans_le hr
  have hh := (div_le_iff₀ (by positivity : 0 < t^2)).mp
    (show 288*D*C/t^2 ≤ ρ from le_max_right ..)
  refine ⟨ρ,hr,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_price (a:=32*(9*((1+ε)/ε)+72/β^2)*C) (by positivity : 0 < t^2)]
    with z hz hw
  have hZ := zero_lt_one.trans_le hz
  have hw' := hw.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hz
    (by decide : 4 ≠ 0)) (sq_nonneg _))
  have hd : 288*((count ε z:ℝ)/ρ)*C ≤ t^2*z^4 := by
    rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hr']
    have hn : (count ε z:ℝ) ≤ D*z^4 := steps he hz
    linarith only [mul_le_mul_of_nonneg_right hn hC,mul_le_mul_of_nonneg_right hh
      (by positivity : 0 ≤ z^4)]
  rw [price]
  linarith only [hd,hw']

end Fringe
end Moat
