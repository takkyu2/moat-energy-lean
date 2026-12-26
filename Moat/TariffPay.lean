module

public import Moat.TariffHigh

/-! # Both outgoing estimates for the actual reflected list
-/

@[expose] public section
noncomputable section
namespace Moat
open Classical Finset Real Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Tariff
open MeasureTheory Moat.Contour Moat.Atlas
variable {L : ℕ} [NeZero L] {i j : ZMod L} {k q : Site L} {e : Arc}
    {α δ ε η A B C d ρ w a b c r t x y z u v : ℝ}
open Moat.Chords Moat.Shear Moat.Spectral Moat.Fiber Moat.Sill
variable {m f μ : Site L → ℝ} {o : Bool} {Z Y W : Finset (Site L)}
    {s D R : ℝ}
local notation "𝒴" => Aperture.disk L r
local notation "𝒲" => Aperture.disk L (r+16*s)

def checkCost (α : ℝ) := 2^2/(4*π*α)
def price (η ε : ℝ) := (1+ε)^2*((1/2+η)*phaseI)
def checkBound (α : ℝ) := 8*checkCost α

theorem loss_le (hα : 0 < α) (hα' : α ≤ 1) (hw : 0 < w)
    (hh : ∀ q, μ q ≠ 0 → gap q 0 ≤ δ*w) (hd : 4*δ ≤ α)
    (hf : Supported α B w f) (hp : ∀ t, 0 ≤ μ t) (hm : ∑ t, μ t = 1)
    (o : Bool) (k : Site L) : loss α B w μ f o k ≤ checkCost α := by
  have ht : 4*π*α ≤ toll α o k := mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)
  obtain ⟨t,h₀,he⟩ := extremal hp hm k (low α B w) o
  have hv : |band (k+t)-band k| ≤ α*w :=
    (shift ..).trans ((gap_comm ..).trans_le ((Patchwork.shift_size (hh t h₀) k).trans
      (by linarith only [mul_le_mul_of_nonneg_right hd hw.le,mul_pos hα hw])))
  have hb := mul_le_mul hv (low_bound (B:=B) hα hα' hw o (k+t))
    (abs_nonneg _) (by positivity)
  rw [←abs_mul,show α*w*(α⁻¹/w) = 1 by field_simp] at hb
  have hu : |1-band k*low α B w o (k+t)| ≤ 2 := by
    rw [show 1-band k*low α B w o (k+t) =
      (1-band (k+t)*low α B w o (k+t))+(band (k+t)-band k)*low α B w o (k+t) by ring]
    exact (abs_add_le ..).trans (by linarith only [hb,unshifted (B:=B) (w:=w) hα o (k+t)])
  have hi := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hi
  rw [loss,mul_pow,checkCost]
  have hr : (f k)^2 * (rest μ band (low α B w) o k)^2 ≤ 2^2 := ((mul_le_of_le_one_left (sq_nonneg _) ((Screen.unit_sq (hf.1 k).1
    (hf.1 k).2).trans (hf.1 k).2)).trans (he.trans hi))
  exact (div_le_div_of_nonneg_right hr (toll_pos hα o k).le).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ht)

def high (α B w : ℝ) (Y W : Finset (Site L)) (μ f : Site L → ℝ) :=
  pay α Y W μ band f (low α B w)

theorem high_sq (hz : Plateau.Window s r ε Z) (he : 0 ≤ ε) (hr : 2*(r+16*s) ≤ ε*α)
    (hα : 0 < α) (hα' : α ≤ 1) (hw : 0 < w)
    (hh : ∀ q, μ q ≠ 0 → gap q 0 ≤ δ*w) (hd : 4*δ ≤ α)
    (hf : Supported α B w f) (hp : ∀ t, 0 ≤ μ t) (hm : ∑ t, μ t = 1)
    (o : Bool) (k : Site L) :
    ∑ j, (high α B w 𝒴 𝒲 μ f o j k)^2 ≤ checkBound α/2 := by
  have hv := loss_le hα hα' hw hh hd hf hp hm o k
  have ht : 0 ≤ loss α B w μ f o k := div_nonneg (sq_nonneg _) (toll_pos hα o k).le
  refine (take_sq hz hα he hr (fun q => f q*rest μ band (low α B w) o q) o k).trans ?_
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity : 0 ≤ 1+ε)
    (by linarith only [hz.small] : 1+ε ≤ 2) 2) hv ht (by norm_num)).trans_eq ?_
  unfold checkBound
  ring

end Tariff
end Moat
