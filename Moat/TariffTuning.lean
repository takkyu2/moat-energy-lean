module

public import Moat.TariffFee

/-! # Volume-independent parameters for the two prices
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

theorem arbitrarily_close (hb : phaseI/2 < b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), price t t < b := by
  have h : Continuous (fun t => price t t) := by unfold price;fun_prop
  have hs : price 0 0 < b := by
    rw [price]
    linarith only [hb]
  exact ((h.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const hs

def Tune (α B η δ ρ τ : ℝ) :=
  0 < ρ ∧ 0 < τ ∧ τ ≤ 1 ∧ ρ*τ ≤ 1 ∧ δ*τ ≤ 1/20 ∧
  8*(B+3)*τ ≤ (α/2)^2 ∧ 2*(B+3)*τ ≤ ρ*(α/2) ∧
  Shift α δ ρ ∧ ∀ o, Stable o (α/2) (B+1) η ρ

variable {τ : ℝ}

theorem tune (hα : 0 < α) (hB : 0 < B) (hη : 0 < η) :
    ∃ δ ρ τ, Tune α B η δ ρ τ := by
  obtain ⟨ρ,hρ,hs⟩ := Fiber.both (half_pos hα) (B+1) hη
  obtain ⟨δ,hd⟩ := shift_exists hα hρ
  have hp := hd.1
  let τ := min 1 (min (1/ρ) (min ((1/20)/δ)
    (min ((α/2)^2/(8*(B+3))) (ρ*(α/2)/(2*(B+3))))))
  have h₀ : τ ≤ 1 := min_le_left ..
  have h₁ : τ ≤ min (1/ρ) (min ((1/20)/δ)
      (min ((α/2)^2/(8*(B+3))) (ρ*(α/2)/(2*(B+3))))) := min_le_right ..
  rw [le_min_iff,le_min_iff,le_min_iff] at h₁
  exact ⟨δ,ρ,τ,hρ,by unfold τ;positivity,h₀,
    (le_div_iff₀' hρ).mp h₁.1,(le_div_iff₀' hp).mp h₁.2.1,
    (le_div_iff₀' (by positivity)).mp h₁.2.2.1,
    (le_div_iff₀' (by positivity)).mp h₁.2.2.2,hd,hs⟩

theorem configured (hα : 0 < α) (hB : 0 < B) (ht : Tune α B η δ ρ τ)
    (hw : 0 < w) (hw' : w ≤ τ) (hl : step L ≤ w) (hm : 4*step L ≤ ρ*w) :
    Mesh L (α/2) (B+1) w ρ ∧ w ≤ 1 ∧ Shift α δ ρ ∧ δ*w ≤ 1/20 ∧
      ∀ o, Stable o (α/2) (B+1) η ρ := by
  obtain ⟨hp,_,ht,_,hh,ha,hb,hd,hs⟩ := ht
  refine ⟨mesh (half_pos hα) (by positivity) hp hw (hw'.trans ht) ?_ ?_ hl hm,
    hw'.trans ht,hd,(mul_le_mul_of_nonneg_left hw' hd.1.le).trans hh,hs⟩
  · linarith only [mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ 8*(B+3)),ha]
  linarith only [mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ 2*(B+3)),hb]

end Tariff
end Moat
