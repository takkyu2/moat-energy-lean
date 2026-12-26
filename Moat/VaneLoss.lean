module

public import Moat.VaneBack
public import Moat.FluxRows

/-! # The high radial channel loses only a relative factor under smoothing
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Vane

open Moat.Chords Moat.Shear Moat.Spectral Moat.Sill Moat.Plateau Moat.Aperture
variable {L : ℕ} [NeZero L] {Z Y W X : Finset (Site L)}
  {k l v q p i j : Site L} {α η A C B d t r a w u s ε b δ e ρ σ : ℝ} {n : ℕ}
  {o : Bool} {m f h g₀ μ : Site L → ℝ} {U : Bool → Site L → ℝ}
local notation "𝒴" => disk L r
local notation "𝒲" => disk L (r+16*s)
local notation "𝒳" => Cloud.part L u
local notation "𝑉" => volume L

theorem shift_sq (hz : Plateau.Window s r ε Z) (hα : 0 < α)
    (he : 0 ≤ ε) (hr : 2*(r+16*s) ≤ ε*α)
    (hx : 0 < (X.card:ℝ)) (ht : ∀ x ∈ X, gap x 0 ≤ t) (hu : 4*n*t ≤ ε*α)
    (o : Bool) (k : Site L) :
    ∑ j, Tray.run X (reflected α 𝒴 𝒲 o) n k j^2 ≤ (1+ε)^3/Sill.toll α o k := by
  refine run_sq hx ht ?_
  intro l hl
  refine (reflected_sq hz hα he hr o l).trans ?_
  have hh := Sill.compare he o (show gap k l ≤ ε*α by rw [gap_comm]; exact hl.trans hu)
  rw [div_le_div_iff₀ (toll_pos hα o l) (toll_pos hα o k)]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg ((1:ℝ)+ε))).trans_eq (by ring)

def high (X : Finset (Site L)) (n : ℕ) (α B w : ℝ) (Y W : Finset (Site L))
    (μ f : Site L → ℝ) := receive X n α Y W μ Tariff.band f (Tariff.low α B w)

theorem high_sq (hz : Plateau.Window s r ε Z) (hα : 0 < α)
    (he : 0 ≤ ε) (hr : 2*(r+16*s) ≤ ε*α)
    (hx : 0 < (X.card:ℝ)) (ht : ∀ x ∈ X, gap x 0 ≤ t) (hu : 4*n*t ≤ ε*α)
    (B w : ℝ) (μ f : Site L → ℝ) (o : Bool) (k : Site L) :
    ∑ j, (high X n α B w 𝒴 𝒲 μ f o j k)^2 ≤ (1+ε)^3*Tariff.loss α B w μ f o k := by
  simp only [high,receive,mul_pow,←mul_sum]
  refine (mul_le_mul_of_nonneg_left (shift_sq hz hα he hr hx ht hu o k) (by positivity)).trans_eq ?_
  unfold Tariff.loss
  ring

theorem weigh (hz : Plateau.Window s r ε Z) (hα : 0 < α)
    (he : 0 ≤ ε) (hr : 2*(r+16*s) ≤ ε*α)
    (hx : 0 < (X.card:ℝ)) (ht : ∀ x ∈ X, gap x 0 ≤ t) (hu : 4*n*t ≤ ε*α)
    (B w : ℝ) (μ f z : Site L → ℝ) (hp : ∀ k, 0 ≤ z k) (o : Bool) :
    Flux.tally z (high X n α B w 𝒴 𝒲 μ f) o ≤
      (1+ε)^3*∑ k, z k*Tariff.loss α B w μ f o k := by
  rw [Flux.tally,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_left_comm ((1+ε)^3)]
  exact mul_le_mul_of_nonneg_left (high_sq hz hα he hr hx ht hu B w μ f o k) (hp k)

end Vane
end Moat
