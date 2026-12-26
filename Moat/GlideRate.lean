module

public import Moat.GlideMove

/-! # Uniform bounds above and below the radial crossover
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real
open scoped ComplexConjugate InnerProductSpace


namespace Glide
open Moat.SpanPair
open Moat.Chords Moat.Cloud Moat.Across Moat.Aperture Moat.Spectral
variable {L : ℕ} [NeZero L] {k l q v z : Site L}
    {Z Y : Finset (Site L)} {r d t A B : ℝ} {f g : Site L → ℝ}


open Moat.Track
variable {H : ℕ} {u : ℝ} {P i : Site L} {x y : Ix H}

open Moat.Opposite
variable {k' l' : Site L} {τ w a b : ℝ}


open Moat.Pane
variable {Q : Site L}

open Moat.Dual Moat.Localized
variable {S R X : Finset (Site L)} {N j : ℕ} {ψ : Wave (Site L)}
  {M : Family L Unit (Site L)} {rep : Repulsion}
  {W : Site L → Site L → Site L → ℝ} {U : Site L → Site L → ℝ}

variable {h w : ℝ} {m : ℕ}


def speed (L N j : ℕ) (r τ : ℝ) :=
  √(volume L/τ) + ((j:ℝ)+1)*√N/(r*τ)

theorem speed_pos (L N j : ℕ) (hr : 0 < r) (hτ : 0 < τ) :
    0 ≤ speed L N j r τ := by
  unfold speed
  positivity

omit [NeZero L] in
theorem running_le (hτ : 0 < τ) (hr : 0 < r) (ht : 0 < t) (ha : a ≤ r*τ) :
    running L N j r τ t a ≤ 4*10^106*t*speed L N j r τ := by
  rw [running,speed,div_le_iff₀ (by positivity)]
  have he : a*√(volume L/τ) ≤ r*τ*√(volume L/τ) :=
    mul_le_mul_of_nonneg_right ha (sqrt_nonneg _)
  rw [mul_assoc (4*10^106*t),add_mul,div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith only [he,sqrt_nonneg (N:ℝ)]) (by positivity)

theorem small_fare (hψ : State rep N ψ) (hr : 0 < r) (hτ : 0 < τ) (ht : 0 < t)
    (ht' : t ≤ r*τ) :
    10^70*(10^52*(t/(r*τ)))*fare ψ S R τ t t ≤
      10^122*t*speed L N j r τ*√(occ ψ S) := by
  rw [fare,div_self ht.ne',one_mul,mul_left_comm,mul_comm (_*speed ..)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  have he := mul_le_mul_of_nonneg_right ht' (sqrt_nonneg (volume L/τ))
  have hm := (sqrt_le_sqrt (occ_le hψ R)).trans
    (le_mul_of_one_le_left (sqrt_nonneg _) (show 1 ≤ (j:ℝ)+1 by simp))
  rw [speed,show 10^70*(10^52*(t/(r*τ))) = 10^122*t/(r*τ) by ring,
    div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc (10^122*t),add_mul,
    div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith only [he,hm]) (by positivity)

theorem big_fare (hψ : State rep N ψ) (hr : 0 < r) (hτ : 0 < τ) (ht : 0 < t)
    (ha : 0 < a) (ha' : r*τ ≤ 4*a) :
    10^70*2*fare ψ S R τ t a ≤ 10^72*t*speed L N j r τ*√(occ ψ S) := by
  rw [fare,mul_left_comm,mul_comm (_*speed ..)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  have hm := (sqrt_le_sqrt (occ_le hψ R)).trans
    (le_mul_of_one_le_left (sqrt_nonneg _) (show 1 ≤ (j:ℝ)+1 by simp))
  have hx : √(occ ψ R)/a ≤ 4*(((j:ℝ)+1)*√N/(r*τ)) := by
    rw [←mul_div_assoc,div_le_div_iff₀ ha (by positivity)]
    exact (mul_le_mul hm ha' (by positivity) (by positivity)).trans_eq (by ring)
  rw [speed,div_mul_eq_mul_div,mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left hx ht.le,
    show 0 ≤ t*√(volume L/τ) by positivity,
    show 0 ≤ t*(((j:ℝ)+1)*√N/(r*τ)) by positivity]

end Glide
end Moat
