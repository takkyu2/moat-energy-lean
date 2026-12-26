module

public import Moat.TariffPay

/-! # A common price for the two radial channels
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

theorem high_sum (hz : Plateau.Window s r ε Z) (he : 0 ≤ ε) (hr : 2*(r+16*s) ≤ ε*α)
    (h : Mesh L (α/2) (B+1) w ρ) (hs : Stable true (α/2) (B+1) η ρ)
    (hη : 0 < η) (hw : w ≤ 1) (hd : Shift α δ ρ)
    (hf : Supported α B w f) (hp : ∀ t, 0 ≤ μ t) (hm : ∑ t, μ t = 1)
    (hh : ∀ q, μ q ≠ 0 → gap q 0 ≤ δ*w) (o : Bool) :
    ∑ j, area (high α B w 𝒴 𝒲 μ f o j) ≤ price η ε*w*Moat.volume L := by
  have hα : 0 < α := by linarith only [h.alpha]
  refine (take_area hz hα he hr (fun q => f q*rest μ band (low α B w) o q) o).trans ?_
  refine (mul_le_mul_of_nonneg_left (high_area h hs hη hw hd hf hp hm hh o)
    (sq_nonneg _)).trans_eq ?_
  rw [price]
  ring

theorem price_pos (hη : 0 < η) (he : 0 ≤ ε) : 0 < price η ε := by
  have := phaseI_pos
  unfold price
  positivity

theorem low_sum (h : Mesh L (α/2) (B+1) w ρ) (hs : Stable false (α/2) (B+1) η ρ)
    (hη : 0 < η) (hρ : 0 ≤ ρ) (he : 0 ≤ ε) (o : Bool) :
    area (low α B w o : Site L → ℝ) ≤ price η ε*Moat.volume L/w := by
  refine (low_area h hs hη hρ o).trans ?_
  have hw := h.width
  have hv := volume_pos L
  have hi := phaseI_pos
  apply div_le_div_of_nonneg_right _ hw.le
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
    (by positivity : 0 ≤ (1/2+η)*phaseI) (one_le_pow₀ (le_add_of_nonneg_right he))) hv.le

theorem high_inside (hf : Supported α B w f) (hb : B*w < d)
    (Y W : Finset (Site L)) (μ : Site L → ℝ) (o : Bool) :
    Receiver.inside d (high α B w Y W μ f o) := by
  intro j k hk
  have he : f k = 0 := by_contra fun hn => hb.not_ge (hk.trans (hf.2 k hn).2)
  simp [high,Sill.pay,takeIn,he]

theorem shift_exists (hα : 0 < α) (hρ : 0 < ρ) : ∃ δ, Shift α δ ρ := by
  let δ := min (1/2) (min (α/4) (ρ/2))
  have hi : δ ≤ min (α/4) (ρ/2) := min_le_right ..
  exact ⟨δ,by unfold δ; positivity,by linarith only [show δ ≤ 1/2 from min_le_left ..],
    by linarith only [hi.trans (min_le_left ..)],by linarith only [hi.trans (min_le_right ..)]⟩

end Tariff
end Moat
